import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSquareRup01

namespace Cached8101.FiveSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d2875 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ ¬ v 150 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b15 : v 15 := u4x0 (d2873 v h) (neg2 b150) (neg2 b105) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b152 : ¬ v 152 := u3x0 (d2867 v h) (neg2 b105) (neg2 b73)
  have b153 : ¬ v 153 := u3x0 (d2870 v h) (neg2 b105) (neg2 b73)
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b96 : ¬ v 96 := u2x0 (d2871 v h) (neg2 b154)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b124 : ¬ v 124 := u2x0 h.g5.c768 b87
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b80 : ¬ v 80 := u6x2 (d2743 v h) (neg2 b78) (neg2 b95) b109 (neg2 b105) (neg2 b73)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b122 : v 122 := u4x3 (d2461 v h) b124 (neg2 b120) b123
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b7 : v 7 := u3x2 h.g5.c755 (neg2 b122) (neg2 b51)
  exact u4x4 h.g0.c24 (neg2 b1) (neg2 b7) (neg2 b15) (neg2 b18)

theorem d2876 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b153 : ¬ v 153 := u3x0 (d2870 v h) (neg2 b105) (neg2 b73)
  have b152 : ¬ v 152 := u3x0 (d2867 v h) (neg2 b105) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b96 : ¬ v 96 := u2x0 (d2871 v h) (neg2 b154)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b100 : v 100 := u4x0 (d2875 v h) (neg2 b150) (neg2 b105) (neg2 b73)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : ¬ v 104 := u5x1 (d2874 v h) (neg2 b100) (neg2 b150) (neg2 b105) (neg2 b73)
  exact u3x3 (d2457 v h) b103 b104 b102

theorem d2877 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr z)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  exact u3x3 (d2457 v h) b103 b104 b102

theorem d2878 (v : Nat → Prop) (h : Inputs v) : v 104 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : ¬ v 104 := fun z => rejected (Or.inl z)
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b91 : ¬ v 91 := u2x1 (d2417 v h) (neg2 b103)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b80 : ¬ v 80 := u6x2 (d2743 v h) (neg2 b78) (neg2 b95) b109 (neg2 b105) (neg2 b73)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  exact u4x4 (d2458 v h) b109 b108 (neg2 b105) b107

theorem d2879 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b104 : v 104 := u3x0 (d2878 v h) (neg2 b105) (neg2 b73)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b150 : ¬ v 150 := u3x0 (d2876 v h) (neg2 b105) (neg2 b73)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b124 : ¬ v 124 := u2x0 h.g5.c768 b87
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b80 : ¬ v 80 := u6x2 (d2743 v h) (neg2 b78) (neg2 b95) b109 (neg2 b105) (neg2 b73)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b122 : v 122 := u4x3 (d2461 v h) b124 (neg2 b120) b123
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b7 : v 7 := u3x2 h.g5.c755 (neg2 b122) (neg2 b51)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b15 : ¬ v 15 := u4x2 h.g0.c24 (neg2 b1) (neg2 b7) (neg2 b18)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b21 : v 21 := u3x2 h.g8.c1218 (neg2 b191) (neg2 b58)
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b14 : ¬ v 14 := u4x1 h.g1.c144 (neg2 b8) (neg2 b18) (neg2 b21)
  exact u3x3 h.g8.c1173 (neg2 b187) (neg2 b58) b14

theorem d2882 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 243 ∨ v 193 ∨ ¬ v 22 ∨ ¬ v 105 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  have b19 : v 19 := u3x2 h.g7.c1023 (neg2 b163) (neg2 b77)
  have b24 : ¬ v 24 := u4x2 h.g1.c160 (neg2 b6) (neg2 b10) (neg2 b26)
  have b15 : ¬ v 15 := u4x0 h.g2.c235 (neg2 b19) (neg2 b22) (neg2 b26)
  have b54 : ¬ v 54 := u3x1 h.g12.c1730 (neg2 b243) b24
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2883 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 243 ∨ v 193 ∨ ¬ v 22 ∨ ¬ v 105 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b128 : v 128 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b19 : v 19 := u3x2 h.g5.c795 (neg2 b128) (neg2 b77)
  have b24 : ¬ v 24 := u4x2 h.g1.c160 (neg2 b6) (neg2 b10) (neg2 b26)
  have b15 : ¬ v 15 := u4x0 h.g2.c235 (neg2 b19) (neg2 b22) (neg2 b26)
  have b54 : ¬ v 54 := u3x1 h.g12.c1730 (neg2 b243) b24
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2884 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 243 ∨ v 193 ∨ ¬ v 196 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b115 : ¬ v 115 := u3x1 h.g9.c1267 (neg2 b196) b24
  have b54 : ¬ v 54 := u3x1 h.g12.c1730 (neg2 b243) b24
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2885 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 95 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b150 : ¬ v 150 := u3x0 (d2876 v h) (neg2 b105) (neg2 b73)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b100 : v 100 := u3x0 (d2879 v h) (neg2 b105) (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b24 : v 24 := u5x0 (d2884 v h) (neg2 b243) b193 (neg2 b196) b190
  have b104 : v 104 := u3x0 (d2878 v h) (neg2 b105) (neg2 b73)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b163 : ¬ v 163 := u10x0 (d2882 v h) (neg2 b6) (neg2 b76) (neg2 b77) (neg2 b26) (neg2 b243) b193 (neg2 b22) (neg2 b105) b190
  have b128 : ¬ v 128 := u10x0 (d2883 v h) (neg2 b6) (neg2 b76) (neg2 b77) (neg2 b26) (neg2 b243) b193 (neg2 b22) (neg2 b105) b190
  have b3 : ¬ v 3 := u4x0 h.g1.c149 (neg2 b6) (neg2 b22) (neg2 b24)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b162 : ¬ v 162 := u4x1 (d2624 v h) (neg2 b60) (neg2 b107) (neg2 b73)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b9 : ¬ v 9 := u4x1 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b26)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b127 : ¬ v 127 := u3x0 h.g5.c786 (neg2 b51) b9
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : ¬ v 125 := u4x2 (d2462 v h) b127 b128 b129
  exact u2x2 h.g9.c1309 (neg2 b200) b125

theorem d2886 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b150 : ¬ v 150 := u3x0 (d2876 v h) (neg2 b105) (neg2 b73)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b100 : v 100 := u3x0 (d2879 v h) (neg2 b105) (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b24 : v 24 := u5x0 (d2884 v h) (neg2 b243) b193 (neg2 b196) b190
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b107 : ¬ v 107 := u4x0 (d2885 v h) (neg2 b95) (neg2 b105) (neg2 b73)
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b36 : ¬ v 36 := u4x2 h.g3.c338 (neg2 b22) (neg2 b24) (neg2 b38)
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b61 : ¬ v 61 := u3x0 h.g4.c473 (neg2 b80) b36
  exact u3x3 (d2453 v h) b60 b61 b62

theorem d2887 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b135 : ¬ v 135 := u3x0 (d2791 v h) (neg2 b105) (neg2 b73)
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b170 : ¬ v 170 := u3x0 (d2848 v h) (neg2 b105) (neg2 b73)
  have b241 : ¬ v 241 := u2x0 h.g11.c1704 b170
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b195 : ¬ v 195 := u3x0 (d2861 v h) (neg2 b105) (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b150 : ¬ v 150 := u3x0 (d2876 v h) (neg2 b105) (neg2 b73)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b104 : v 104 := u3x0 (d2878 v h) (neg2 b105) (neg2 b73)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b72 : ¬ v 72 := u2x1 h.g12.c1764 (neg2 b247)
  have b102 : ¬ v 102 := u2x0 h.g4.c620 b72
  have b100 : v 100 := u3x0 (d2879 v h) (neg2 b105) (neg2 b73)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b95 : ¬ v 95 := u3x0 (d2886 v h) (neg2 b105) (neg2 b73)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b15 : ¬ v 15 := u3x1 (d2864 v h) (neg2 b96) (neg2 b22)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b239 : v 239 := u5x2 h.g11.c1674 (neg2 b84) b238 b240 b241
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b54 : ¬ v 54 := u3x1 h.g11.c1693 (neg2 b239) b17
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d2890 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 244 ∨ ¬ v 248 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b130 : v 130 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b34 : v 34 := u3x2 h.g12.c1777 (neg2 b248) (neg2 b130)
  have b27 : v 27 := u3x2 h.g12.c1740 (neg2 b244) (neg2 b130)
  exact u4x4 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31) (neg2 b34)

theorem d2891 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 130 ∨ v 187 ∨ v 207 ∨ v 203 ∨ v 62 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b188 : ¬ v 188 := u4x3 h.g13.c1881 (neg2 b61) (neg2 b91) (neg2 b179)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b1 : v 1 := u3x2 h.g10.c1362 (neg2 b205) (neg2 b140)
  have b4 : v 4 := u3x2 h.g10.c1400 (neg2 b209) (neg2 b145)
  exact u4x4 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3) (neg2 b4)

theorem d2892 (v : Nat → Prop) (h : Inputs v) : v 130 ∨ v 187 ∨ v 227 ∨ v 207 ∨ v 203 ∨ v 62 ∨ v 88 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b130 : ¬ v 130 := fun z => rejected (Or.inl z)
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b81 : ¬ v 81 := u4x3 (d2473 v h) b227 b228 b226
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b60 : v 60 := u7x0 (d2891 v h) b130 b187 b207 b203 b62 (neg2 b73)
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u3x1 (d2269 v h) (neg2 b142) (neg2 b60)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  exact u2x2 h.g10.c1398 (neg2 b209) b165

theorem d2893 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b29 : ¬ v 29 := u5x1 (d2692 v h) (neg2 b96) (neg2 b22) (neg2 b86) (neg2 b85)
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b15 : ¬ v 15 := u3x1 (d2864 v h) (neg2 b96) (neg2 b22)
  have b62 : ¬ v 62 := u3x0 h.g4.c477 (neg2 b84) b15
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b135 : v 135 := u2x1 h.g11.c1697 (neg2 b240)
  have b58 : ¬ v 58 := u6x0 (d2747 v h) b193 (neg2 b26) (neg2 b19) (neg2 b135) (neg2 b73)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b57 : ¬ v 57 := u7x1 (d2792 v h) (neg2 b199) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b53 : ¬ v 53 := u7x1 (d2797 v h) (neg2 b199) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b203 : ¬ v 203 := u2x0 h.g9.c1346 b57
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b227 : ¬ v 227 := u2x0 h.g11.c1569 b57
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b130 : v 130 := u8x0 (d2892 v h) b187 b227 b207 b203 b62 b88 (neg2 b73)
  have b34 : v 34 := u3x2 h.g12.c1777 (neg2 b248) (neg2 b130)
  have b20 : v 20 := u3x2 h.g11.c1703 (neg2 b240) (neg2 b130)
  exact u4x4 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32) (neg2 b34)

theorem d2894 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 200 ∨ ¬ v 196 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b130 : v 130 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b27 : v 27 := u3x2 h.g9.c1269 (neg2 b196) (neg2 b130)
  have b34 : v 34 := u3x2 h.g9.c1314 (neg2 b200) (neg2 b130)
  exact u4x4 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31) (neg2 b34)

theorem d2895 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 247 ∨ ¬ v 239 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b239 : v 239 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b16 : v 16 := u3x2 h.g11.c1692 (neg2 b239) (neg2 b53)
  have b30 : v 30 := u3x2 h.g12.c1766 (neg2 b247) (neg2 b53)
  exact u4x4 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30) (neg2 b32)

theorem d2896 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 187 ∨ v 130 ∨ v 62 ∨ v 88 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b203 : ¬ v 203 := u2x0 h.g9.c1346 b57
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b227 : ¬ v 227 := u2x0 h.g11.c1569 b57
  exact u8x8 (d2892 v h) b130 b187 b227 b207 b203 b62 b88 (neg2 b73)

theorem d2897 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b15 : ¬ v 15 := u3x1 (d2864 v h) (neg2 b96) (neg2 b22)
  have b29 : ¬ v 29 := u5x1 (d2692 v h) (neg2 b96) (neg2 b22) (neg2 b86) (neg2 b85)
  have b241 : ¬ v 241 := u3x0 h.g11.c1705 (neg2 b140) b15
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b62 : ¬ v 62 := u3x0 h.g4.c477 (neg2 b84) b15
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b240 : ¬ v 240 := u4x0 (d2893 v h) (neg2 b22) (neg2 b96) (neg2 b73)
  have b239 : v 239 := u5x2 h.g11.c1674 (neg2 b84) b238 b240 b241
  have b58 : v 58 := u2x1 h.g11.c1689 (neg2 b239)
  have b54 : ¬ v 54 := u3x1 h.g11.c1693 (neg2 b239) b17
  have b135 : ¬ v 135 := u6x4 (d2747 v h) (neg2 b58) b193 (neg2 b26) (neg2 b19) (neg2 b73)
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b195 : ¬ v 195 := u4x3 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b192)
  have b199 : ¬ v 199 := u4x3 h.g13.c2128 (neg2 b96) (neg2 b104) (neg2 b192)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b130 : ¬ v 130 := u4x0 (d2894 v h) (neg2 b200) (neg2 b196) (neg2 b96)
  have b53 : ¬ v 53 := u4x0 (d2895 v h) (neg2 b247) (neg2 b239) (neg2 b96)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b57 : v 57 := u6x0 (d2896 v h) b187 b130 b62 b88 (neg2 b73)
  have b34 : v 34 := u3x2 h.g12.c1770 (neg2 b247) (neg2 b57)
  have b20 : v 20 := u3x2 h.g11.c1696 (neg2 b239) (neg2 b57)
  exact u4x4 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32) (neg2 b34)

theorem d2898 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 200 ∨ ¬ v 57 ∨ ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b248 : ¬ v 248 := u3x0 h.g12.c1776 (neg2 b125) b33
  have b193 : ¬ v 193 := u4x2 h.g13.c2130 (neg2 b96) (neg2 b104) (neg2 b200)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b27 : v 27 := u3x2 h.g12.c1733 (neg2 b243) (neg2 b57)
  have b135 : ¬ v 135 := u6x4 (d2747 v h) (neg2 b58) b193 (neg2 b26) (neg2 b19) (neg2 b73)
  have b34 : ¬ v 34 := u4x3 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31)
  have b20 : ¬ v 20 := u4x1 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b27)
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b247 : ¬ v 247 := u3x0 h.g12.c1770 (neg2 b57) b34
  have b239 : ¬ v 239 := u3x0 h.g11.c1696 (neg2 b57) b20
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b29 : v 29 := u3x2 h.g12.c1779 (neg2 b249) (neg2 b140)
  have b15 : v 15 := u3x2 h.g11.c1705 (neg2 b241) (neg2 b140)
  exact u4x4 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b29) (neg2 b32)

theorem d2899 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 57 ∨ ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b22 : ¬ v 22 := u3x0 (d2897 v h) (neg2 b96) (neg2 b73)
  have b245 : ¬ v 245 := u3x0 h.g12.c1742 (neg2 b140) b22
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b193 : ¬ v 193 := u4x2 h.g13.c2130 (neg2 b96) (neg2 b104) (neg2 b200)
  have b243 : ¬ v 243 := u5x0 (d2898 v h) (neg2 b200) (neg2 b57) (neg2 b96) (neg2 b73)
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b135 : v 135 := u2x1 h.g12.c1734 (neg2 b244)
  have b120 : ¬ v 120 := u3x1 h.g12.c1738 (neg2 b244) b25
  have b35 : v 35 := u3x2 h.g9.c1315 (neg2 b200) (neg2 b135)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b21 : ¬ v 21 := u4x1 h.g2.c270 (neg2 b18) (neg2 b32) (neg2 b35)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b192 : ¬ v 192 := u3x0 h.g8.c1225 (neg2 b135) b21
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b20 : ¬ v 20 := u4x1 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b27)
  exact u3x3 h.g8.c1217 (neg2 b191) (neg2 b57) b20

theorem d2900 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 57 ∨ ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b199 : ¬ v 199 := u7x0 (d2792 v h) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b200 : ¬ v 200 := u4x0 (d2899 v h) (neg2 b57) (neg2 b96) (neg2 b73)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b241 : ¬ v 241 := u3x0 h.g11.c1705 (neg2 b140) b15
  have b22 : ¬ v 22 := u3x0 (d2897 v h) (neg2 b96) (neg2 b73)
  have b245 : ¬ v 245 := u3x0 h.g12.c1742 (neg2 b140) b22
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b239 : ¬ v 239 := u2x0 h.g11.c1689 b58
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b240 : v 240 := u5x3 h.g11.c1674 (neg2 b84) b238 b239 b241
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b115 : ¬ v 115 := u3x1 h.g11.c1700 (neg2 b240) b17
  have b120 : ¬ v 120 := u3x1 h.g12.c1738 (neg2 b244) b25
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b20 : v 20 := u3x2 h.g8.c1217 (neg2 b191) (neg2 b57)
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  exact u4x4 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b26) (neg2 b27)

theorem d2901 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b199 : ¬ v 199 := u7x0 (d2792 v h) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b200 : ¬ v 200 := u4x0 (d2899 v h) (neg2 b57) (neg2 b96) (neg2 b73)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b241 : ¬ v 241 := u3x0 h.g11.c1705 (neg2 b140) b15
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b58 : v 58 := u4x0 (d2900 v h) (neg2 b57) (neg2 b96) (neg2 b73)
  have b135 : ¬ v 135 := u6x4 (d2747 v h) (neg2 b58) b193 (neg2 b26) (neg2 b19) (neg2 b73)
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b239 : v 239 := u5x2 h.g11.c1674 (neg2 b84) b238 b240 b241
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b20 : v 20 := u3x2 h.g11.c1696 (neg2 b239) (neg2 b57)
  have b34 : v 34 := u3x2 h.g12.c1770 (neg2 b247) (neg2 b57)
  exact u4x4 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32) (neg2 b34)

theorem d2902 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 193 ∨ ¬ v 130 ∨ ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b130 : v 130 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b22 : ¬ v 22 := u3x0 (d2897 v h) (neg2 b96) (neg2 b73)
  have b245 : ¬ v 245 := u3x0 h.g12.c1742 (neg2 b140) b22
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b27 : v 27 := u3x2 h.g9.c1269 (neg2 b196) (neg2 b130)
  have b200 : ¬ v 200 := u4x1 (d2894 v h) (neg2 b130) (neg2 b196) (neg2 b96)
  have b20 : ¬ v 20 := u4x1 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b27)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b192 : ¬ v 192 := u3x0 h.g8.c1224 (neg2 b130) b20
  have b191 : ¬ v 191 := u9x0 (d2601 v h) (neg2 b58) b17 (neg2 b18) (neg2 b84) (neg2 b201) (neg2 b32) b240 b238
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2903 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 130 ∨ ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b130 : v 130 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b22 : ¬ v 22 := u3x0 (d2897 v h) (neg2 b96) (neg2 b73)
  have b245 : ¬ v 245 := u3x0 h.g12.c1742 (neg2 b140) b22
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b239 : ¬ v 239 := u2x0 h.g11.c1689 b58
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b248 : ¬ v 248 := u4x2 (d2890 v h) (neg2 b130) (neg2 b244) (neg2 b96)
  have b27 : v 27 := u3x2 h.g12.c1740 (neg2 b244) (neg2 b130)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b20 : ¬ v 20 := u4x1 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b27)
  have b29 : v 29 := u3x2 h.g12.c1779 (neg2 b249) (neg2 b140)
  have b240 : ¬ v 240 := u3x0 h.g11.c1703 (neg2 b130) b20
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  exact u3x3 h.g11.c1705 (neg2 b241) (neg2 b140) b15

theorem d2904 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 130 ∨ ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : ¬ v 193 := fun z => rejected (Or.inl z)
  have b130 : v 130 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : v 58 := u4x0 (d2903 v h) (neg2 b130) (neg2 b96) (neg2 b73)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b135 : v 135 := u5x0 (d2902 v h) b193 (neg2 b130) (neg2 b96) (neg2 b73)
  exact u6x6 (d2747 v h) (neg2 b58) b193 (neg2 b26) (neg2 b19) (neg2 b135) (neg2 b73)

theorem d2905 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u4x3 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b193)
  have b196 : ¬ v 196 := u4x3 h.g13.c2100 (neg2 b96) (neg2 b100) (neg2 b193)
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d2906 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b22 : ¬ v 22 := u3x0 (d2897 v h) (neg2 b96) (neg2 b73)
  have b62 : ¬ v 62 := u3x0 h.g4.c478 (neg2 b85) b22
  have b57 : ¬ v 57 := u3x0 (d2901 v h) (neg2 b96) (neg2 b73)
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b227 : ¬ v 227 := u2x0 h.g11.c1569 b57
  have b193 : ¬ v 193 := u3x0 (d2905 v h) (neg2 b96) (neg2 b73)
  have b130 : ¬ v 130 := u4x1 (d2904 v h) b193 (neg2 b96) (neg2 b73)
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b187 : v 187 := u6x1 (d2896 v h) b57 b130 b62 b88 (neg2 b73)
  have b81 : ¬ v 81 := u4x3 (d2473 v h) b227 b228 b226
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b61 : ¬ v 61 := u4x1 (d2777 v h) (neg2 b187) (neg2 b91) (neg2 b73)
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  exact u4x4 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b167) (neg2 b60)

theorem d2907 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 143 ∨ ¬ v 165 ∨ ¬ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  exact u4x4 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b167) (neg2 b60)

theorem d2908 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 129 ∨ v 124 ∨ v 118 ∨ v 201 ∨ ¬ v 3 ∨ ¬ v 165 ∨ ¬ v 187 ∨ ¬ v 100 ∨ v 193 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b61 : ¬ v 61 := u4x1 (d2777 v h) (neg2 b187) (neg2 b91) (neg2 b73)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b38 : ¬ v 38 := u4x3 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b36)
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b11 : v 11 := u3x2 h.g8.c1141 (neg2 b179) (neg2 b165)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b167 : ¬ v 167 := u4x2 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b60)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b11) (neg2 b36)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b87 : ¬ v 87 := u3x1 h.g7.c1065 (neg2 b169) b41
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b27 : v 27 := u3x2 h.g7.c1063 (neg2 b169) (neg2 b85)
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b7 : ¬ v 7 := u4x0 h.g0.c80 (neg2 b11) (neg2 b32) (neg2 b34)
  have b9 : ¬ v 9 := u4x0 h.g0.c61 (neg2 b11) (neg2 b26) (neg2 b27)
  have b115 : ¬ v 115 := u4x3 (d2460 v h) b119 b118 b117
  have b122 : ¬ v 122 := u3x0 h.g5.c755 (neg2 b51) b7
  have b127 : ¬ v 127 := u3x0 h.g5.c786 (neg2 b51) b9
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b120 : ¬ v 120 := u4x1 (d2461 v h) b124 b123 b122
  have b125 : ¬ v 125 := u4x2 (d2462 v h) b127 b128 b129
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b24 : v 24 := u3x2 h.g9.c1260 (neg2 b195) (neg2 b54)
  have b31 : ¬ v 31 := u7x2 (d2797 v h) (neg2 b199) (neg2 b53) (neg2 b24) (neg2 b104) (neg2 b100) b194
  exact u3x3 h.g9.c1305 (neg2 b199) (neg2 b54) b31

theorem d2909 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 187 ∨ ¬ v 100 ∨ v 193 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b61 : ¬ v 61 := u4x1 (d2777 v h) (neg2 b187) (neg2 b91) (neg2 b73)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b227 : ¬ v 227 := u2x0 h.g11.c1569 b57
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b81 : ¬ v 81 := u4x3 (d2473 v h) b227 b228 b226
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b3 : v 3 := u3x2 h.g10.c1399 (neg2 b209) (neg2 b140)
  have b15 : v 15 := u3x2 h.g10.c1436 (neg2 b213) (neg2 b140)
  have b160 : ¬ v 160 := u5x0 (d2854 v h) (neg2 b209) (neg2 b213) (neg2 b3) (neg2 b15)
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b88 : v 88 := u5x0 (d2907 v h) b143 (neg2 b165) (neg2 b60) (neg2 b73)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b25 : ¬ v 25 := u4x0 h.g3.c373 (neg2 b26) (neg2 b46) (neg2 b47)
  have b33 : ¬ v 33 := u4x1 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b47)
  have b124 : ¬ v 124 := u3x0 h.g5.c772 (neg2 b85) b25
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b1 : ¬ v 1 := u11x0 (d2908 v h) b129 b124 b118 b201 (neg2 b3) (neg2 b165) (neg2 b187) (neg2 b100) b193 (neg2 b73)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b22 : v 22 := u3x2 h.g6.c907 (neg2 b144) (neg2 b85)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b43 : ¬ v 43 := u4x2 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b46)
  have b23 : ¬ v 23 := u4x3 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22)
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b248 : ¬ v 248 := u4x0 (d2547 v h) (neg2 b196) (neg2 b200) (neg2 b26)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d2910 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 12 ∨ v 167 ∨ ¬ v 187 ∨ ¬ v 100 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b61 : ¬ v 61 := u4x1 (d2777 v h) (neg2 b187) (neg2 b91) (neg2 b73)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b3 : v 3 := u3x2 h.g10.c1399 (neg2 b209) (neg2 b140)
  have b11 : v 11 := u3x2 h.g8.c1141 (neg2 b179) (neg2 b165)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b38 : ¬ v 38 := u4x3 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b36)
  have b41 : ¬ v 41 := u4x3 h.g1.c194 (neg2 b3) (neg2 b12) (neg2 b36)
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b87 : ¬ v 87 := u3x1 h.g7.c1065 (neg2 b169) b41
  have b7 : ¬ v 7 := u4x0 h.g0.c80 (neg2 b11) (neg2 b32) (neg2 b34)
  have b8 : ¬ v 8 := u4x0 h.g1.c185 (neg2 b12) (neg2 b32) (neg2 b34)
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b124 : ¬ v 124 := u2x0 h.g5.c768 b87
  have b122 : ¬ v 122 := u3x0 h.g5.c755 (neg2 b51) b7
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b120 : ¬ v 120 := u4x1 (d2461 v h) b124 b123 b122
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d2913 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 115 ∨ ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 187 ∨ ¬ v 100 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b17 : ¬ v 17 := u4x3 h.g1.c133 (neg2 b4) (neg2 b6) (neg2 b16)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u4x1 (d2777 v h) (neg2 b187) (neg2 b91) (neg2 b73)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b31 : ¬ v 31 := u4x2 h.g1.c182 (neg2 b6) (neg2 b12) (neg2 b34)
  have b8 : ¬ v 8 := u4x0 h.g1.c185 (neg2 b12) (neg2 b32) (neg2 b34)
  have b30 : ¬ v 30 := u4x2 h.g1.c178 (neg2 b4) (neg2 b12) (neg2 b34)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b200 : ¬ v 200 := u3x0 h.g9.c1312 (neg2 b115) b31
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b117 : v 117 := u4x2 (d2460 v h) b119 b118 (neg2 b115)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b5 : v 5 := u3x2 h.g5.c724 (neg2 b117) (neg2 b51)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b24 : v 24 := u3x2 h.g9.c1267 (neg2 b196) (neg2 b115)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  exact u4x4 h.g0.c55 (neg2 b5) (neg2 b9) (neg2 b24) (neg2 b26)

theorem d2914 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 24 ∨ v 199 ∨ ¬ v 115 ∨ v 118 ∨ ¬ v 51 ∨ ¬ v 100 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b200 : ¬ v 200 := u3x0 h.g9.c1312 (neg2 b115) b31
  have b117 : v 117 := u4x2 (d2460 v h) b119 b118 (neg2 b115)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b5 : v 5 := u3x2 h.g5.c724 (neg2 b117) (neg2 b51)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b9 : ¬ v 9 := u4x1 h.g0.c55 (neg2 b5) (neg2 b24) (neg2 b26)
  exact u3x3 h.g8.c1140 (neg2 b179) (neg2 b160) b9

theorem d2915 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 142 ∨ v 199 ∨ ¬ v 115 ∨ v 118 ∨ ¬ v 12 ∨ ¬ v 57 ∨ ¬ v 51 ∨ ¬ v 76 ∨ ¬ v 100 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b24 : v 24 := u3x2 h.g9.c1267 (neg2 b196) (neg2 b115)
  have b27 : ¬ v 27 := u4x3 h.g1.c161 (neg2 b6) (neg2 b12) (neg2 b24)
  have b243 : ¬ v 243 := u3x0 h.g12.c1733 (neg2 b57) b27
  have b31 : v 31 := u8x0 (d2914 v h) (neg2 b24) b199 (neg2 b115) b118 (neg2 b51) (neg2 b100) (neg2 b73)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b244 : ¬ v 244 := u3x0 h.g12.c1738 (neg2 b120) b25
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b22 : v 22 := u3x2 h.g12.c1742 (neg2 b245) (neg2 b140)
  have b29 : ¬ v 29 := u4x2 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b31)
  have b3 : ¬ v 3 := u4x0 h.g1.c149 (neg2 b6) (neg2 b22) (neg2 b24)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d2916 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 57 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b23 : v 23 := u3x2 h.g9.c1259 (neg2 b195) (neg2 b53)
  exact u4x4 h.g1.c157 (neg2 b4) (neg2 b12) (neg2 b23) (neg2 b27)

theorem d2917 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 100 ∨ v 193 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b61 : ¬ v 61 := u4x1 (d2777 v h) (neg2 b187) (neg2 b91) (neg2 b73)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b57 : v 57 := u6x0 (d2909 v h) (neg2 b187) (neg2 b100) b193 b130 (neg2 b73)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b12 : v 12 := u3x2 h.g8.c1172 (neg2 b187) (neg2 b57)
  have b209 : ¬ v 209 := u6x0 (d2910 v h) (neg2 b12) b167 (neg2 b187) (neg2 b100) (neg2 b73)
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b4 : v 4 := u3x2 h.g10.c1386 (neg2 b207) (neg2 b53)
  have b17 : ¬ v 17 := u4x3 h.g1.c133 (neg2 b4) (neg2 b6) (neg2 b16)
  have b20 : ¬ v 20 := u4x3 h.g1.c136 (neg2 b4) (neg2 b12) (neg2 b16)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b191 : ¬ v 191 := u3x0 h.g8.c1217 (neg2 b57) b20
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b34 : ¬ v 34 := u7x0 (d2913 v h) (neg2 b115) (neg2 b4) (neg2 b12) (neg2 b187) (neg2 b100) (neg2 b73)
  have b199 : ¬ v 199 := u3x0 h.g9.c1307 (neg2 b57) b34
  have b195 : ¬ v 195 := u5x0 (d2916 v h) (neg2 b4) (neg2 b12) (neg2 b57) (neg2 b53)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b24 : v 24 := u3x2 h.g9.c1267 (neg2 b196) (neg2 b115)
  have b142 : v 142 := u11x1 (d2915 v h) (neg2 b196) b199 (neg2 b115) b118 (neg2 b12) (neg2 b57) (neg2 b51) (neg2 b76) (neg2 b100) (neg2 b73)
  have b27 : ¬ v 27 := u4x3 h.g1.c161 (neg2 b6) (neg2 b12) (neg2 b24)
  have b31 : v 31 := u8x0 (d2914 v h) (neg2 b24) b199 (neg2 b115) b118 (neg2 b51) (neg2 b100) (neg2 b73)
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b243 : ¬ v 243 := u3x0 h.g12.c1733 (neg2 b57) b27
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b172 : ¬ v 172 := u4x0 (d2787 v h) (neg2 b1) (neg2 b60) (neg2 b73)
  have b244 : ¬ v 244 := u3x0 h.g12.c1738 (neg2 b120) b25
  have b81 : ¬ v 81 := u4x3 (d2473 v h) b227 b228 b226
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  exact u3x3 (d2471 v h) (neg2 b170) b173 b172

theorem d2919 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 118 ∨ ¬ v 196 ∨ v 187 ∨ ¬ v 100 ∨ v 193 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b199 : ¬ v 199 := u4x3 h.g14.c2158 (neg2 b100) (neg2 b104) (neg2 b196)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b61 : ¬ v 61 := u4x0 h.g13.c1911 (neg2 b95) (neg2 b179) (neg2 b192)
  have b189 : ¬ v 189 := u4x2 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b192)
  have b24 : v 24 := u3x2 h.g9.c1267 (neg2 b196) (neg2 b115)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b8 : v 8 := u3x2 h.g8.c1177 (neg2 b188) (neg2 b120)
  have b31 : v 31 := u8x0 (d2914 v h) (neg2 b24) b199 (neg2 b115) b118 (neg2 b51) (neg2 b100) (neg2 b73)
  exact u4x4 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d2920 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 145 ∨ ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 140 := by
  apply Classical.byContradiction
  intro rejected
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u3x2 h.g12.c1742 (neg2 b245) (neg2 b140)
  have b23 : v 23 := u3x2 h.g12.c1743 (neg2 b245) (neg2 b145)
  exact u4x4 h.g3.c337 (neg2 b22) (neg2 b23) (neg2 b36) (neg2 b37)

theorem d2921 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 196 ∨ ¬ v 57 ∨ v 187 ∨ ¬ v 100 ∨ v 193 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b199 : ¬ v 199 := u4x3 h.g14.c2158 (neg2 b100) (neg2 b104) (neg2 b196)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b169 : ¬ v 169 := u3x0 h.g7.c1063 (neg2 b85) b27
  have b243 : ¬ v 243 := u3x0 h.g12.c1733 (neg2 b57) b27
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b91 : ¬ v 91 := u7x0 (d2919 v h) b118 (neg2 b196) b187 (neg2 b100) b193 (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b245 : ¬ v 245 := u5x0 (d2920 v h) (neg2 b145) (neg2 b36) (neg2 b37) (neg2 b140)
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b25 : v 25 := u7x4 (d2336 v h) (neg2 b57) b245 b197 b27 (neg2 b85) (neg2 b69)
  have b135 : v 135 := u2x1 h.g12.c1734 (neg2 b244)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b28 : v 28 := u3x2 h.g9.c1270 (neg2 b196) (neg2 b135)
  have b14 : v 14 := u3x2 h.g6.c850 (neg2 b137) (neg2 b69)
  have b10 : ¬ v 10 := u4x0 h.g1.c167 (neg2 b14) (neg2 b26) (neg2 b28)
  have b35 : ¬ v 35 := u4x3 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32)
  have b160 : ¬ v 160 := u3x1 h.g8.c1185 (neg2 b189) b10
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2922 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 12 ∨ ¬ v 196 ∨ ¬ v 57 ∨ v 187 ∨ ¬ v 100 ∨ v 193 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b27 : v 27 := u7x0 (d2921 v h) (neg2 b196) (neg2 b57) b187 (neg2 b100) b193 (neg2 b73)
  have b10 : ¬ v 10 := u4x0 h.g1.c166 (neg2 b12) (neg2 b26) (neg2 b27)
  have b199 : ¬ v 199 := u4x3 h.g14.c2158 (neg2 b100) (neg2 b104) (neg2 b196)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b22 : ¬ v 22 := u4x2 h.g1.c152 (neg2 b3) (neg2 b12) (neg2 b27)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b160 : ¬ v 160 := u3x1 h.g8.c1185 (neg2 b189) b10
  have b144 : ¬ v 144 := u3x0 h.g6.c907 (neg2 b85) b22
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b16 : ¬ v 16 := u4x1 h.g2.c274 (neg2 b15) (neg2 b36) (neg2 b37)
  have b20 : ¬ v 20 := u4x3 h.g1.c131 (neg2 b3) (neg2 b12) (neg2 b15)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b191 : ¬ v 191 := u3x0 h.g8.c1217 (neg2 b57) b20
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b18 : v 18 := u3x2 h.g8.c1222 (neg2 b192) (neg2 b120)
  have b19 : v 19 := u3x2 h.g8.c1223 (neg2 b192) (neg2 b125)
  exact u5x5 (d2375 v h) (neg2 b88) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)

theorem d2923 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 196 ∨ v 187 ∨ ¬ v 100 ∨ v 193 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b118 : v 118 := u7x1 (d2919 v h) (neg2 b91) (neg2 b196) b187 (neg2 b100) b193 (neg2 b73)
  have b80 : v 80 := u2x1 h.g5.c730 (neg2 b118)
  have b17 : v 17 := u3x2 h.g5.c733 (neg2 b118) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  exact u4x4 h.g2.c280 (neg2 b16) (neg2 b17) (neg2 b37) (neg2 b38)

theorem d2924 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 123 ∨ ¬ v 36 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 120 ∨ ¬ v 32 ∨ ¬ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b122 : ¬ v 122 := u3x0 h.g5.c756 (neg2 b69) b8
  have b124 : ¬ v 124 := u2x0 h.g5.c768 b87
  exact u4x4 (d2461 v h) b124 (neg2 b120) b123 b122

theorem d2925 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 57 ∨ v 187 ∨ ¬ v 100 ∨ v 193 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b199 : ¬ v 199 := u4x3 h.g14.c2158 (neg2 b100) (neg2 b104) (neg2 b196)
  have b27 : v 27 := u7x0 (d2921 v h) (neg2 b196) (neg2 b57) b187 (neg2 b100) b193 (neg2 b73)
  have b91 : ¬ v 91 := u6x0 (d2923 v h) (neg2 b196) b187 (neg2 b100) b193 (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b12 : ¬ v 12 := u8x1 (d2922 v h) (neg2 b90) (neg2 b196) (neg2 b57) b187 (neg2 b100) b193 (neg2 b73)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b165 : ¬ v 165 := u3x1 h.g8.c1186 (neg2 b189) b12
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b29 : ¬ v 29 := u8x0 (d2924 v h) b123 (neg2 b36) (neg2 b3) (neg2 b69) (neg2 b120) (neg2 b32) (neg2 b100)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b143 : v 143 := u5x2 (d2322 v h) b29 b108 (neg2 b86) (neg2 b90)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b248 : ¬ v 248 := u4x0 (d2547 v h) (neg2 b196) (neg2 b200) (neg2 b26)
  have b16 : ¬ v 16 := u4x1 h.g2.c274 (neg2 b15) (neg2 b36) (neg2 b37)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b34 : v 34 := u3x2 h.g12.c1770 (neg2 b247) (neg2 b57)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b23 : v 23 := u3x2 h.g6.c938 (neg2 b149) (neg2 b85)
  exact u4x4 h.g2.c325 (neg2 b23) (neg2 b27) (neg2 b30) (neg2 b34)

theorem d2926 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b124 : v 124 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b87 : v 87 := u2x1 h.g5.c768 (neg2 b124)
  have b25 : v 25 := u3x2 h.g5.c772 (neg2 b124) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  exact u4x4 h.g3.c352 (neg2 b25) (neg2 b26) (neg2 b39) (neg2 b40)

theorem d2927 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 108 ∨ ¬ v 145 ∨ ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 90 ∨ ¬ v 32 ∨ ¬ v 100 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b23 : ¬ v 23 := u4x0 h.g3.c345 (neg2 b26) (neg2 b37) (neg2 b40)
  have b29 : ¬ v 29 := u4x0 h.g3.c381 (neg2 b32) (neg2 b36) (neg2 b39)
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b143 : v 143 := u5x2 (d2322 v h) b29 b108 (neg2 b86) (neg2 b90)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  exact u4x4 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36) (neg2 b37)

theorem d2929 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 90 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 100 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b23 : v 23 := u3x2 h.g6.c938 (neg2 b149) (neg2 b85)
  have b29 : ¬ v 29 := u5x2 (d2297 v h) (neg2 b73) (neg2 b30) (neg2 b90) (neg2 b60)
  have b33 : ¬ v 33 := u4x3 h.g2.c324 (neg2 b23) (neg2 b26) (neg2 b30)
  have b34 : ¬ v 34 := u4x3 h.g2.c325 (neg2 b23) (neg2 b27) (neg2 b30)
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  exact u7x7 (d2344 v h) b34 (neg2 b57) b29 b249 b33 (neg2 b86) (neg2 b90)

theorem d2930 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 57 ∨ ¬ v 100 ∨ v 193 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b187 : ¬ v 187 := u5x0 (d2917 v h) (neg2 b100) b193 b130 (neg2 b73)
  have b196 : ¬ v 196 := u6x0 (d2925 v h) (neg2 b57) b187 (neg2 b100) b193 (neg2 b73)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b109 : ¬ v 109 := u5x0 (d2803 v h) (neg2 b100) (neg2 b86) (neg2 b32) (neg2 b36)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b149 : ¬ v 149 := u6x0 (d2929 v h) (neg2 b90) (neg2 b27) (neg2 b57) (neg2 b100) (neg2 b73)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b15 : ¬ v 15 := u4x0 h.g2.c274 (neg2 b16) (neg2 b36) (neg2 b37)
  have b46 : v 46 := u3x2 h.g11.c1574 (neg2 b227) (neg2 b55)
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b31 : ¬ v 31 := u4x0 h.g3.c411 (neg2 b32) (neg2 b45) (neg2 b46)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b18 : v 18 := u3x2 h.g10.c1425 (neg2 b211) (neg2 b55)
  have b17 : ¬ v 17 := u4x0 h.g2.c306 (neg2 b18) (neg2 b45) (neg2 b46)
  have b54 : ¬ v 54 := u3x1 h.g10.c1424 (neg2 b211) b17
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b144 : v 144 := u7x4 (d2270 v h) (neg2 b90) b143 b108 b109 (neg2 b60) b176
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b200 : ¬ v 200 := u3x0 h.g9.c1312 (neg2 b115) b31
  have b22 : v 22 := u3x2 h.g6.c907 (neg2 b144) (neg2 b85)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b34 : ¬ v 34 := u4x3 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b29)
  exact u3x3 h.g9.c1307 (neg2 b199) (neg2 b57) b34

theorem d2931 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 91 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b4 : v 4 := u3x2 h.g6.c929 (neg2 b148) (neg2 b76)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  exact u4x4 h.g2.c217 (neg2 b4) (neg2 b6) (neg2 b44) (neg2 b45)

theorem d2934 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 44 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 51 ∨ ¬ v 16 ∨ ¬ v 55 ∨ ¬ v 100 ∨ v 212 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b15 : ¬ v 15 := u4x0 h.g2.c274 (neg2 b16) (neg2 b36) (neg2 b37)
  have b1 : ¬ v 1 := u4x0 h.g0.c85 (neg2 b2) (neg2 b36) (neg2 b37)
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b18 : v 18 := u3x2 h.g10.c1425 (neg2 b211) (neg2 b55)
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b46 : ¬ v 46 := u4x3 h.g2.c302 (neg2 b16) (neg2 b18) (neg2 b44)
  exact u3x3 h.g4.c601 (neg2 b100) (neg2 b88) b46

theorem d2935 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 2 ∨ v 119 ∨ ¬ v 36 ∨ ¬ v 51 ∨ ¬ v 115 ∨ ¬ v 91 ∨ ¬ v 27 ∨ ¬ v 55 ∨ ¬ v 57 ∨ ¬ v 100 ∨ v 212 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b37 : ¬ v 37 := u10x0 (d2934 v h) (neg2 b44) (neg2 b2) (neg2 b36) (neg2 b51) (neg2 b16) (neg2 b55) (neg2 b100) b212 (neg2 b73)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b117 : v 117 := u4x2 (d2460 v h) b119 b118 (neg2 b115)
  have b5 : v 5 := u3x2 h.g5.c724 (neg2 b117) (neg2 b51)
  have b45 : ¬ v 45 := u4x3 h.g1.c112 (neg2 b2) (neg2 b5) (neg2 b44)
  have b74 : ¬ v 74 := u3x1 h.g5.c729 (neg2 b117) b45
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b256 : ¬ v 256 := u3x0 h.g13.c1849 (neg2 b115) b45
  have b142 : ¬ v 142 := u2x0 h.g6.c888 b74
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b48 : ¬ v 48 := u4x3 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b47)
  exact u3x3 h.g13.c1845 (neg2 b255) (neg2 b57) b48

theorem d2936 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 110 ∨ ¬ v 36 ∨ ¬ v 51 ∨ ¬ v 115 ∨ ¬ v 91 ∨ ¬ v 27 ∨ ¬ v 55 ∨ ¬ v 57 ∨ ¬ v 100 ∨ v 212 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b112 : v 112 := u4x1 (d2459 v h) b113 (neg2 b110) b114
  have b2 : v 2 := u3x2 h.g5.c693 (neg2 b112) (neg2 b51)
  have b44 : ¬ v 44 := u13x0 (d2935 v h) (neg2 b2) b119 (neg2 b36) (neg2 b51) (neg2 b115) (neg2 b91) (neg2 b27) (neg2 b55) (neg2 b57) (neg2 b100) b212 (neg2 b73)
  have b81 : ¬ v 81 := u3x1 h.g4.c514 (neg2 b91) b44
  have b74 : ¬ v 74 := u3x1 h.g5.c698 (neg2 b112) b44
  have b256 : ¬ v 256 := u3x0 h.g13.c1848 (neg2 b110) b44
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b142 : ¬ v 142 := u2x0 h.g6.c888 b74
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b48 : ¬ v 48 := u4x3 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b47)
  exact u3x3 h.g13.c1845 (neg2 b255) (neg2 b57) b48

theorem d2937 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 100 ∨ v 193 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b187 : ¬ v 187 := u5x0 (d2917 v h) (neg2 b100) b193 b130 (neg2 b73)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b196 : ¬ v 196 := u6x0 (d2925 v h) (neg2 b57) b187 (neg2 b100) b193 (neg2 b73)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b90 : ¬ v 90 := u6x0 (d2930 v h) (neg2 b57) (neg2 b100) b193 b130 (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b61 : ¬ v 61 := u4x0 h.g13.c1911 (neg2 b95) (neg2 b179) (neg2 b192)
  have b189 : ¬ v 189 := u4x2 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b192)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b87 : v 87 := u12x0 (d2936 v h) (neg2 b110) (neg2 b36) (neg2 b51) (neg2 b115) (neg2 b91) (neg2 b27) (neg2 b55) (neg2 b57) (neg2 b100) b212 (neg2 b73)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b26) (neg2 b36) (neg2 b40)
  have b41 : ¬ v 41 := u4x3 h.g3.c355 (neg2 b26) (neg2 b27) (neg2 b40)
  have b25 : ¬ v 25 := u4x0 h.g3.c352 (neg2 b26) (neg2 b39) (neg2 b40)
  have b244 : v 244 := u7x1 (d2486 v h) (neg2 b140) b196 b22 b25 (neg2 b85) (neg2 b51)
  have b165 : ¬ v 165 := u3x1 h.g12.c1822 (neg2 b253) b41
  have b135 : v 135 := u2x1 h.g12.c1734 (neg2 b244)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b14 : v 14 := u3x2 h.g8.c1180 (neg2 b188) (neg2 b135)
  have b21 : v 21 := u3x2 h.g8.c1225 (neg2 b192) (neg2 b135)
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b8 : v 8 := u3x2 h.g10.c1388 (neg2 b207) (neg2 b55)
  have b18 : v 18 := u3x2 h.g10.c1425 (neg2 b211) (neg2 b55)
  exact u4x4 h.g1.c144 (neg2 b8) (neg2 b14) (neg2 b18) (neg2 b21)

theorem d2938 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 27 ∨ ¬ v 165 ∨ ¬ v 26 ∨ ¬ v 104 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b41 : v 41 := u3x2 h.g12.c1822 (neg2 b253) (neg2 b165)
  exact u4x4 h.g3.c355 (neg2 b26) (neg2 b27) (neg2 b40) (neg2 b41)

theorem d2939 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 110 ∨ ¬ v 16 ∨ v 113 ∨ v 243 ∨ ¬ v 51 ∨ ¬ v 213 ∨ ¬ v 104 ∨ ¬ v 85 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b11 : v 11 := u3x2 h.g8.c1141 (neg2 b179) (neg2 b165)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b87 : ¬ v 87 := u6x0 (d2938 v h) (neg2 b27) (neg2 b165) (neg2 b26) (neg2 b104) (neg2 b73)
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b112 : v 112 := u4x1 (d2459 v h) b113 (neg2 b110) b114
  have b2 : v 2 := u3x2 h.g5.c693 (neg2 b112) (neg2 b51)
  have b23 : ¬ v 23 := u4x2 h.g0.c52 (neg2 b2) (neg2 b11) (neg2 b27)
  have b244 : ¬ v 244 := u3x0 h.g12.c1736 (neg2 b110) b23
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b13 : v 13 := u3x2 h.g8.c1142 (neg2 b179) (neg2 b170)
  have b21 : v 21 := u3x2 h.g10.c1441 (neg2 b213) (neg2 b170)
  exact u4x4 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16) (neg2 b21)

theorem d2940 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 243 ∨ ¬ v 47 ∨ ¬ v 213 ∨ ¬ v 60 ∨ v 187 ∨ ¬ v 104 ∨ ¬ v 85 ∨ v 193 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b15 : v 15 := u3x2 h.g10.c1436 (neg2 b213) (neg2 b140)
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b37 : ¬ v 37 := u4x3 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b189 : ¬ v 189 := u4x2 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b192)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b27 : ¬ v 27 := u10x0 (d2939 v h) (neg2 b110) (neg2 b16) b113 b243 (neg2 b51) (neg2 b213) (neg2 b104) (neg2 b85) (neg2 b73)
  have b169 : ¬ v 169 := u3x0 h.g7.c1063 (neg2 b85) b27
  have b245 : ¬ v 245 := u3x0 h.g12.c1747 (neg2 b165) b27
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b1 : ¬ v 1 := u4x1 (d2513 v h) (neg2 b73) (neg2 b167) (neg2 b60)
  have b24 : v 24 := u3x2 h.g12.c1737 (neg2 b244) (neg2 b115)
  have b23 : v 23 := u3x2 h.g12.c1736 (neg2 b244) (neg2 b110)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  exact u11x11 (d2361 v h) (neg2 b47) (neg2 b110) (neg2 b115) b142 b118 b113 (neg2 b24) (neg2 b51) (neg2 b95) (neg2 b23) (neg2 b26)

theorem d2941 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 213 ∨ ¬ v 60 ∨ v 187 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b15 : v 15 := u3x2 h.g10.c1436 (neg2 b213) (neg2 b140)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b16 : ¬ v 16 := u4x1 h.g2.c274 (neg2 b15) (neg2 b36) (neg2 b37)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : ¬ v 145 := u3x1 h.g10.c1437 (neg2 b213) b16
  exact u2x2 h.g8.c1181 (neg2 b189) b145

theorem d2942 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 193 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b187 : ¬ v 187 := u5x0 (d2917 v h) (neg2 b100) b193 b130 (neg2 b73)
  have b57 : ¬ v 57 := u5x0 (d2937 v h) (neg2 b100) b193 b130 (neg2 b73)
  have b203 : ¬ v 203 := u2x0 h.g9.c1346 b57
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b88 : v 88 := u6x4 (d2896 v h) b57 b187 b130 b62 (neg2 b73)
  have b60 : v 60 := u7x0 (d2891 v h) b130 b187 b207 b203 b62 (neg2 b73)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b25 : ¬ v 25 := u4x0 h.g3.c373 (neg2 b26) (neg2 b46) (neg2 b47)
  have b90 : ¬ v 90 := u5x0 (d2941 v h) (neg2 b213) (neg2 b60) b187 (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b196 : ¬ v 196 := u6x1 (d2923 v h) (neg2 b91) b187 (neg2 b100) b193 (neg2 b73)
  have b243 : v 243 := u10x1 (d2940 v h) (neg2 b91) (neg2 b47) (neg2 b213) (neg2 b60) b187 (neg2 b104) (neg2 b85) b193 (neg2 b73)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d2943 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 192 ∨ v 187 ∨ ¬ v 88 ∨ ¬ v 91 ∨ v 100 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b255 : ¬ v 255 := u10x1 (d2362 v h) (neg2 b192) b187 (neg2 b24) (neg2 b51) (neg2 b95) (neg2 b23) (neg2 b26) (neg2 b104) (neg2 b91)
  have b45 : ¬ v 45 := u4x2 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b47)
  have b256 : v 256 := u4x2 (d2475 v h) (neg2 b88) b255 b254
  exact u3x3 h.g13.c1849 (neg2 b256) (neg2 b115) b45

theorem d2944 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 213 ∨ v 193 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b100 : ¬ v 100 := u4x0 (d2942 v h) b193 b130 (neg2 b73)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b15 : v 15 := u3x2 h.g10.c1436 (neg2 b213) (neg2 b140)
  have b39 : ¬ v 39 := u4x3 h.g2.c276 (neg2 b15) (neg2 b18) (neg2 b36)
  have b80 : ¬ v 80 := u3x1 h.g4.c593 (neg2 b99) b39
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b216 : ¬ v 216 := u2x0 h.g10.c1465 b130
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b22 : ¬ v 22 := u4x2 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b23)
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b3 : ¬ v 3 := u4x0 h.g1.c129 (neg2 b8) (neg2 b15) (neg2 b18)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b217 : ¬ v 217 := u3x0 h.g10.c1473 (neg2 b140) b22
  have b143 : ¬ v 143 := u3x0 h.g6.c900 (neg2 b78) b22
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b215 : v 215 := u5x2 h.g10.c1442 (neg2 b78) b214 b216 b217
  have b88 : v 88 := u5x0 (d2907 v h) b143 (neg2 b165) (neg2 b60) (neg2 b73)
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b55 : ¬ v 55 := u3x1 h.g10.c1462 (neg2 b215) b25
  have b53 : ¬ v 53 := u3x1 h.g10.c1386 (neg2 b207) b4
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b26 : ¬ v 26 := u7x0 (d2943 v h) (neg2 b192) b187 (neg2 b88) (neg2 b91) b100 (neg2 b73)
  have b125 : ¬ v 125 := u3x1 h.g9.c1268 (neg2 b196) b26
  have b56 : ¬ v 56 := u3x1 h.g10.c1463 (neg2 b215) b26
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b19 : v 19 := u3x2 h.g10.c1440 (neg2 b213) (neg2 b160)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c30 (neg2 b9) (neg2 b16) (neg2 b19)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b112 : ¬ v 112 := u3x0 h.g5.c693 (neg2 b51) b2
  exact u4x4 (d2459 v h) b113 b112 (neg2 b110) b114

theorem d2945 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 193 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : ¬ v 100 := u4x0 (d2942 v h) b193 b130 (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b91 : ¬ v 91 := u5x0 (d2944 v h) (neg2 b213) b193 b130 (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  exact u5x5 (d2941 v h) (neg2 b90) (neg2 b213) (neg2 b60) b187 (neg2 b73)

theorem d2946 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 86 ∨ ¬ v 189 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 90 ∨ v 167 ∨ ¬ v 78 ∨ ¬ v 36 ∨ ¬ v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b11 : v 11 := u3x2 h.g8.c1141 (neg2 b179) (neg2 b165)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b29 : ¬ v 29 := u4x2 h.g1.c173 (neg2 b3) (neg2 b12) (neg2 b34)
  have b30 : ¬ v 30 := u4x2 h.g0.c73 (neg2 b2) (neg2 b11) (neg2 b34)
  have b22 : v 22 := u5x0 (d2651 v h) b29 (neg2 b90) (neg2 b86) (neg2 b78)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b23 : ¬ v 23 := u4x1 h.g3.c337 (neg2 b22) (neg2 b36) (neg2 b37)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  exact u3x3 h.g6.c931 (neg2 b148) (neg2 b78) b23

theorem d2947 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 108 ∨ ¬ v 215 ∨ v 26 ∨ ¬ v 90 ∨ ¬ v 99 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inl z))
  have b215 : v 215 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b56 : ¬ v 56 := u3x1 h.g10.c1463 (neg2 b215) b26
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b103 : ¬ v 103 := u3x0 (d2209 v h) b26 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b22 : v 22 := u5x0 (d2651 v h) b29 (neg2 b90) (neg2 b86) (neg2 b78)
  have b143 : v 143 := u5x2 (d2322 v h) b29 b108 (neg2 b86) (neg2 b90)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b25 : ¬ v 25 := u4x3 h.g2.c234 (neg2 b15) (neg2 b18) (neg2 b22)
  have b196 : ¬ v 196 := u3x0 h.g9.c1268 (neg2 b125) b26
  have b55 : ¬ v 55 := u3x1 h.g10.c1462 (neg2 b215) b25
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d2948 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 90 ∨ v 167 ∨ ¬ v 99 ∨ ¬ v 60 ∨ v 216 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b103 : ¬ v 103 := u3x0 (d2209 v h) b26 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b165 : ¬ v 165 := u11x0 (d2946 v h) (neg2 b86) (neg2 b189) (neg2 b3) (neg2 b2) (neg2 b37) (neg2 b90) b167 (neg2 b78) (neg2 b36) (neg2 b179)
  have b217 : ¬ v 217 := u2x0 h.g10.c1472 b165
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b215 : v 215 := u5x2 h.g10.c1442 (neg2 b78) b214 b216 b217
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b56 : ¬ v 56 := u3x1 h.g10.c1463 (neg2 b215) b26
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b29 : v 29 := u7x0 (d2947 v h) b108 (neg2 b215) b26 (neg2 b90) (neg2 b99) (neg2 b73)
  have b30 : ¬ v 30 := u5x1 (d2297 v h) (neg2 b73) (neg2 b29) (neg2 b90) (neg2 b60)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  have b23 : v 23 := u3x2 h.g6.c931 (neg2 b148) (neg2 b78)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b196 : ¬ v 196 := u3x0 h.g9.c1268 (neg2 b125) b26
  have b55 : ¬ v 55 := u3x1 h.g10.c1462 (neg2 b215) b25
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d2949 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 217 ∨ ¬ v 86 ∨ ¬ v 26 ∨ v 112 ∨ ¬ v 145 ∨ ¬ v 2 ∨ v 187 ∨ ¬ v 37 ∨ v 147 ∨ ¬ v 69 ∨ v 132 ∨ ¬ v 18 ∨ ¬ v 78 ∨ ¬ v 51 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b79 : ¬ v 79 := u7x3 (d2280 v h) b30 b147 b112 (neg2 b86) b187 b186
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  have b23 : v 23 := u3x2 h.g6.c931 (neg2 b148) (neg2 b78)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b40 : ¬ v 40 := u4x3 h.g3.c345 (neg2 b23) (neg2 b26) (neg2 b37)
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b122 : ¬ v 122 := u3x0 h.g5.c755 (neg2 b51) b7
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  exact u8x8 (d2252 v h) b87 b217 b197 b122 b132 b25 (neg2 b78) (neg2 b69)

theorem d2950 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 26 ∨ ¬ v 90 ∨ v 167 ∨ v 132 ∨ ¬ v 18 ∨ ¬ v 78 ∨ ¬ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b165 : ¬ v 165 := u11x0 (d2946 v h) (neg2 b86) (neg2 b189) (neg2 b3) (neg2 b2) (neg2 b37) (neg2 b90) b167 (neg2 b78) (neg2 b36) (neg2 b179)
  have b217 : ¬ v 217 := u2x0 h.g10.c1472 b165
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b30 : v 30 := u16x0 (d2949 v h) b217 (neg2 b86) (neg2 b26) b112 (neg2 b145) (neg2 b2) b187 (neg2 b37) b147 (neg2 b69) b132 (neg2 b18) (neg2 b78) (neg2 b51) (neg2 b73)
  have b29 : ¬ v 29 := u5x2 (d2297 v h) (neg2 b73) (neg2 b30) (neg2 b90) (neg2 b60)
  have b79 : ¬ v 79 := u6x3 (d2277 v h) b29 (neg2 b90) (neg2 b60) (neg2 b86) b176
  have b22 : v 22 := u5x0 (d2651 v h) b29 (neg2 b90) (neg2 b86) (neg2 b78)
  have b143 : v 143 := u5x2 (d2322 v h) b29 b108 (neg2 b86) (neg2 b90)
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b26) (neg2 b36)
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b8 : ¬ v 8 := u4x1 h.g1.c129 (neg2 b3) (neg2 b15) (neg2 b18)
  have b25 : ¬ v 25 := u4x3 h.g2.c234 (neg2 b15) (neg2 b18) (neg2 b22)
  have b122 : ¬ v 122 := u3x0 h.g5.c756 (neg2 b69) b8
  exact u8x8 (d2252 v h) b87 b217 b197 b122 b132 b25 (neg2 b78) (neg2 b69)

theorem d2951 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 120 ∨ ¬ v 115 ∨ v 118 ∨ v 123 ∨ ¬ v 32 ∨ ¬ v 79 ∨ ¬ v 90 ∨ ¬ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b29 : ¬ v 29 := u5x2 (d2297 v h) (neg2 b73) (neg2 b30) (neg2 b90) (neg2 b60)
  have b7 : ¬ v 7 := u4x1 h.g0.c71 (neg2 b2) (neg2 b30) (neg2 b32)
  have b5 : ¬ v 5 := u4x1 h.g0.c70 (neg2 b2) (neg2 b30) (neg2 b31)
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b122 : ¬ v 122 := u3x0 h.g5.c755 (neg2 b51) b7
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b124 : v 124 := u4x0 (d2461 v h) (neg2 b120) b123 b122
  have b119 : v 119 := u4x0 (d2460 v h) b118 b117 (neg2 b115)
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b46 : v 46 := u3x2 h.g5.c774 (neg2 b124) (neg2 b88)
  have b45 : v 45 := u3x2 h.g5.c743 (neg2 b119) (neg2 b88)
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45) (neg2 b46)

theorem d2952 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 193 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b213 : ¬ v 213 := u4x0 (d2945 v h) b193 b130 (neg2 b73)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b57 : v 57 := u2x1 h.g10.c1420 (neg2 b211)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b100 : ¬ v 100 := u4x0 (d2942 v h) b193 b130 (neg2 b73)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b220 : ¬ v 220 := u2x0 h.g11.c1502 b130
  have b216 : ¬ v 216 := u2x0 h.g10.c1465 b130
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b218 : ¬ v 218 := u2x0 h.g11.c1486 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b26 : v 26 := u7x0 (d2948 v h) (neg2 b90) b167 (neg2 b99) (neg2 b60) b216 (neg2 b73)
  have b86 : ¬ v 86 := u9x0 (d2950 v h) (neg2 b26) (neg2 b90) b167 b132 (neg2 b18) (neg2 b78) (neg2 b60) (neg2 b73)
  have b104 : ¬ v 104 := u2x0 h.g4.c635 b86
  have b135 : ¬ v 135 := u2x1 (d2711 v h) b104
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b19 : v 19 := u3x2 h.g4.c631 (neg2 b103) (neg2 b77)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b123 : ¬ v 123 := u3x0 h.g5.c765 (neg2 b78) b25
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b54 : ¬ v 54 := u3x1 h.g10.c1424 (neg2 b211) b17
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b195 : ¬ v 195 := u4x3 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b192)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b30 : ¬ v 30 := u10x0 (d2951 v h) (neg2 b120) (neg2 b115) b118 b123 (neg2 b32) (neg2 b79) (neg2 b90) (neg2 b60) (neg2 b73)
  have b221 : ¬ v 221 := u3x0 h.g11.c1511 (neg2 b145) b30
  have b148 : ¬ v 148 := u3x0 h.g6.c932 (neg2 b79) b30
  have b219 : v 219 := u5x2 h.g11.c1479 (neg2 b79) b218 b220 b221
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b21 : v 21 := u3x2 h.g10.c1427 (neg2 b211) (neg2 b58)
  have b35 : v 35 := u3x2 h.g11.c1501 (neg2 b219) (neg2 b58)
  exact u4x4 h.g2.c270 (neg2 b18) (neg2 b21) (neg2 b32) (neg2 b35)

theorem d2953 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 88 ∨ v 114 ∨ ¬ v 120 ∨ v 189 ∨ ¬ v 115 ∨ v 123 ∨ ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 23 ∨ ¬ v 16 ∨ v 113 ∨ ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 51 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b2 : ¬ v 2 := u4x0 h.g0.c49 (neg2 b5) (neg2 b23) (neg2 b24)
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b112 : ¬ v 112 := u3x0 h.g5.c693 (neg2 b51) b2
  have b122 : ¬ v 122 := u3x0 h.g5.c755 (neg2 b51) b7
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b124 : v 124 := u4x0 (d2461 v h) (neg2 b120) b123 b122
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b46 : v 46 := u3x2 h.g5.c774 (neg2 b124) (neg2 b88)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b44 : ¬ v 44 := u4x2 h.g2.c302 (neg2 b16) (neg2 b18) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g2.c222 (neg2 b6) (neg2 b8) (neg2 b46)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b255 : ¬ v 255 := u3x0 h.g13.c1841 (neg2 b53) b44
  have b256 : ¬ v 256 := u3x0 h.g13.c1849 (neg2 b115) b45
  exact u4x4 (d2475 v h) (neg2 b88) b255 b256 b254

theorem d2954 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 114 ∨ ¬ v 120 ∨ v 189 ∨ ¬ v 115 ∨ v 123 ∨ ¬ v 8 ∨ ¬ v 23 ∨ ¬ v 91 ∨ ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b5 : ¬ v 5 := u16x0 (d2953 v h) (neg2 b88) b114 (neg2 b120) b189 (neg2 b115) b123 (neg2 b8) (neg2 b6) (neg2 b23) (neg2 b16) b113 (neg2 b24) (neg2 b18) (neg2 b51) (neg2 b73)
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b119 : v 119 := u4x0 (d2460 v h) b118 b117 (neg2 b115)
  have b87 : v 87 := u2x1 h.g5.c737 (neg2 b119)
  have b45 : v 45 := u3x2 h.g5.c743 (neg2 b119) (neg2 b88)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b44 : ¬ v 44 := u4x2 h.g3.c364 (neg2 b23) (neg2 b24) (neg2 b45)
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b43 : ¬ v 43 := u4x2 h.g3.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b81 : ¬ v 81 := u3x1 h.g4.c514 (neg2 b91) b44
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  exact u3x3 (d2471 v h) (neg2 b170) b173 b172

theorem d2955 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 120 ∨ ¬ v 115 ∨ v 118 ∨ v 123 ∨ ¬ v 86 ∨ ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 23 ∨ ¬ v 16 ∨ ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b5 : ¬ v 5 := u4x1 h.g0.c49 (neg2 b2) (neg2 b23) (neg2 b24)
  have b122 : ¬ v 122 := u3x0 h.g5.c755 (neg2 b51) b7
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b124 : v 124 := u4x0 (d2461 v h) (neg2 b120) b123 b122
  have b119 : v 119 := u4x0 (d2460 v h) b118 b117 (neg2 b115)
  have b32 : v 32 := u3x2 h.g5.c773 (neg2 b124) (neg2 b86)
  have b31 : v 31 := u3x2 h.g5.c742 (neg2 b119) (neg2 b86)
  exact u4x4 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d2956 (v : Nat → Prop) (h : Inputs v) : v 114 ∨ ¬ v 120 ∨ v 189 ∨ ¬ v 115 ∨ v 123 ∨ ¬ v 8 ∨ ¬ v 23 ∨ ¬ v 91 ∨ v 167 ∨ ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 60 ∨ v 208 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : ¬ v 114 := fun z => rejected (Or.inl z)
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b2 : ¬ v 2 := u13x0 (d2955 v h) (neg2 b120) (neg2 b115) b118 b123 (neg2 b86) (neg2 b8) (neg2 b6) (neg2 b23) (neg2 b16) (neg2 b24) (neg2 b18) (neg2 b51)
  have b112 : ¬ v 112 := u3x0 h.g5.c693 (neg2 b51) b2
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b88 : ¬ v 88 := u13x0 (d2954 v h) b114 (neg2 b120) b189 (neg2 b115) b123 (neg2 b8) (neg2 b23) (neg2 b91) (neg2 b24) (neg2 b18) (neg2 b60) (neg2 b73)
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  exact u3x3 h.g10.c1386 (neg2 b207) (neg2 b53) b4

theorem d2957 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : ¬ v 193 := fun z => rejected (Or.inl z)
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b100 : ¬ v 100 := u4x0 (d2942 v h) b193 b130 (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b213 : ¬ v 213 := u4x0 (d2945 v h) b193 b130 (neg2 b73)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b57 : v 57 := u2x1 h.g10.c1420 (neg2 b211)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b90 : ¬ v 90 := u4x0 (d2952 v h) b193 b130 (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b123 : ¬ v 123 := u3x0 h.g5.c765 (neg2 b78) b25
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b54 : ¬ v 54 := u3x1 h.g10.c1424 (neg2 b211) b17
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b189 : ¬ v 189 := u4x2 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b192)
  have b195 : ¬ v 195 := u4x3 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b192)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b114 : v 114 := u14x0 (d2956 v h) (neg2 b120) b189 (neg2 b115) b123 (neg2 b8) (neg2 b23) (neg2 b91) b167 (neg2 b24) (neg2 b18) (neg2 b60) b208 (neg2 b73)
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b32 : ¬ v 32 := u4x3 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30)
  have b31 : ¬ v 31 := u4x3 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30)
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b122 : v 122 := u4x3 (d2461 v h) b124 (neg2 b120) b123
  have b117 : v 117 := u4x2 (d2460 v h) b119 b118 (neg2 b115)
  have b7 : v 7 := u3x2 h.g5.c755 (neg2 b122) (neg2 b51)
  have b5 : v 5 := u3x2 h.g5.c724 (neg2 b117) (neg2 b51)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2958 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 193 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u4x3 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b193)
  have b196 : ¬ v 196 := u4x3 h.g13.c2091 (neg2 b95) (neg2 b99) (neg2 b193)
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d2962 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 34 ∨ v 33 ∨ ¬ v 55 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b193 : v 193 := u3x0 (d2957 v h) b130 (neg2 b73)
  have b99 : ¬ v 99 := u3x0 (d2958 v h) (neg2 b193) (neg2 b73)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b169 : ¬ v 169 := u3x0 h.g7.c1064 (neg2 b86) b34
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b15 : v 15 := u3x2 h.g9.c1227 (neg2 b193) (neg2 b140)
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b247 : ¬ v 247 := u3x0 h.g12.c1770 (neg2 b57) b34
  have b199 : ¬ v 199 := u3x0 h.g9.c1307 (neg2 b57) b34
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b18 : v 18 := u3x2 h.g10.c1425 (neg2 b211) (neg2 b55)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  exact u3x3 h.g12.c1776 (neg2 b248) (neg2 b125) b33

theorem d2963 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 193 ∨ ¬ v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b5 : v 5 := u3x2 h.g8.c1138 (neg2 b179) (neg2 b150)
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b17 : v 17 := u3x2 h.g10.c1438 (neg2 b213) (neg2 b150)
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  have b11 : v 11 := u3x2 h.g8.c1141 (neg2 b179) (neg2 b165)
  exact u4x4 h.g0.c35 (neg2 b5) (neg2 b11) (neg2 b17) (neg2 b20)

theorem d2964 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 18 ∨ v 167 ∨ ¬ v 86 ∨ ¬ v 32 ∨ ¬ v 193 := by
  apply Classical.byContradiction
  intro rejected
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b34 : ¬ v 34 := u4x3 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32)
  exact u3x3 h.g7.c1064 (neg2 b169) (neg2 b86) b34

theorem d2966 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 129 ∨ ¬ v 55 ∨ ¬ v 51 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b193 : v 193 := u3x0 (d2957 v h) b130 (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b99 : ¬ v 99 := u3x0 (d2958 v h) (neg2 b193) (neg2 b73)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b213 : ¬ v 213 := u3x0 (d2963 v h) (neg2 b193) (neg2 b179)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b57 : v 57 := u2x1 h.g10.c1420 (neg2 b211)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b18 : v 18 := u3x2 h.g10.c1425 (neg2 b211) (neg2 b55)
  have b165 : ¬ v 165 := u6x0 (d2964 v h) (neg2 b18) b167 (neg2 b86) (neg2 b32) (neg2 b193)
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b15 : v 15 := u3x2 h.g9.c1227 (neg2 b193) (neg2 b140)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b33 : v 33 := u6x2 (d2962 v h) (neg2 b57) b34 (neg2 b55) b130 (neg2 b73)
  have b247 : ¬ v 247 := u3x0 h.g12.c1770 (neg2 b57) b34
  have b199 : ¬ v 199 := u3x0 h.g9.c1307 (neg2 b57) b34
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b35 : v 35 := u3x2 h.g9.c1315 (neg2 b200) (neg2 b135)
  have b127 : v 127 := u4x0 (d2462 v h) b128 (neg2 b125) b129
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b9 : v 9 := u3x2 h.g5.c786 (neg2 b127) (neg2 b51)
  exact u4x4 h.g0.c83 (neg2 b9) (neg2 b13) (neg2 b33) (neg2 b35)

theorem d2969 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ v 144 ∨ ¬ v 60 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b193 : v 193 := u3x0 (d2957 v h) b130 (neg2 b73)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b5 : v 5 := u3x2 h.g8.c1138 (neg2 b179) (neg2 b150)
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b1 : ¬ v 1 := u4x0 h.g0.c86 (neg2 b5) (neg2 b36) (neg2 b38)
  have b81 : ¬ v 81 := u4x3 (d2473 v h) b227 b228 b226
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d2970 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 18 ∨ ¬ v 55 ∨ v 228 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b17 : v 17 := u3x2 h.g6.c961 (neg2 b153) (neg2 b77)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b46 : ¬ v 46 := u4x3 h.g2.c306 (neg2 b17) (neg2 b18) (neg2 b45)
  exact u3x3 h.g11.c1574 (neg2 b227) (neg2 b55) b46

theorem d2971 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 60 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b193 : v 193 := u3x0 (d2957 v h) b130 (neg2 b73)
  have b213 : ¬ v 213 := u3x0 (d2963 v h) (neg2 b193) (neg2 b179)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b57 : v 57 := u2x1 h.g10.c1420 (neg2 b211)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b99 : ¬ v 99 := u3x0 (d2958 v h) (neg2 b193) (neg2 b73)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b15 : v 15 := u3x2 h.g9.c1227 (neg2 b193) (neg2 b140)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b18 : v 18 := u3x2 h.g10.c1425 (neg2 b211) (neg2 b55)
  have b39 : ¬ v 39 := u4x3 h.g2.c276 (neg2 b15) (neg2 b18) (neg2 b36)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b34 : v 34 := u6x0 (d2966 v h) b129 (neg2 b55) (neg2 b51) b130 (neg2 b73)
  have b152 : ¬ v 152 := u5x0 (d2969 v h) b144 (neg2 b60) b130 (neg2 b73)
  have b153 : ¬ v 153 := u5x0 (d2970 v h) (neg2 b18) (neg2 b55) b228 (neg2 b73)
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b24 : v 24 := u3x2 h.g7.c969 (neg2 b154) (neg2 b85)
  have b31 : v 31 := u3x2 h.g7.c970 (neg2 b154) (neg2 b86)
  exact u4x4 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31) (neg2 b34)

theorem d2972 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : v 123 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b193 : v 193 := u3x0 (d2957 v h) b130 (neg2 b73)
  have b213 : ¬ v 213 := u3x0 (d2963 v h) (neg2 b193) (neg2 b179)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b57 : v 57 := u2x1 h.g10.c1420 (neg2 b211)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b99 : ¬ v 99 := u3x0 (d2958 v h) (neg2 b193) (neg2 b73)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b80 : v 80 := u2x1 h.g5.c761 (neg2 b123)
  have b18 : v 18 := u3x2 h.g5.c764 (neg2 b123) (neg2 b77)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b165 : ¬ v 165 := u6x0 (d2964 v h) (neg2 b18) b167 (neg2 b86) (neg2 b32) (neg2 b193)
  exact u2x2 h.g11.c1547 (neg2 b225) b165

theorem d2973 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 60 ∨ ¬ v 193 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b15 : v 15 := u3x2 h.g9.c1227 (neg2 b193) (neg2 b140)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b17 : v 17 := u3x2 h.g6.c961 (neg2 b153) (neg2 b77)
  have b91 : ¬ v 91 := u3x1 (d2369 v h) (neg2 b153) (neg2 b95)
  have b38 : ¬ v 38 := u4x3 h.g2.c275 (neg2 b15) (neg2 b17) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b253 : ¬ v 253 := u3x0 h.g12.c1819 (neg2 b150) b38
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  exact u8x8 (d2857 v h) (neg2 b90) (neg2 b3) (neg2 b15) (neg2 b193) b187 (neg2 b77) b114 (neg2 b73)

theorem d2974 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b123 : ¬ v 123 := u3x0 (d2972 v h) b130 (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b193 : v 193 := u3x0 (d2957 v h) b130 (neg2 b73)
  have b99 : ¬ v 99 := u3x0 (d2958 v h) (neg2 b193) (neg2 b73)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b5 : v 5 := u3x2 h.g8.c1138 (neg2 b179) (neg2 b150)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b195 : ¬ v 195 := u4x0 (d2971 v h) (neg2 b60) b130 (neg2 b73)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b122 : v 122 := u4x3 (d2461 v h) b124 (neg2 b120) b123
  have b7 : v 7 := u3x2 h.g5.c755 (neg2 b122) (neg2 b51)
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b153 : ¬ v 153 := u4x0 (d2973 v h) (neg2 b60) (neg2 b193) (neg2 b73)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b144 : v 144 := u5x1 (d2969 v h) (neg2 b152) (neg2 b60) b130 (neg2 b73)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b46 : v 46 := u3x2 h.g5.c760 (neg2 b122) (neg2 b74)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  exact u4x4 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b43) (neg2 b46)

theorem d2975 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b60 : ¬ v 60 := u3x0 (d2974 v h) b130 (neg2 b73)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b193 : v 193 := u3x0 (d2957 v h) b130 (neg2 b73)
  have b15 : v 15 := u3x2 h.g9.c1227 (neg2 b193) (neg2 b140)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b188 : ¬ v 188 := u4x3 h.g13.c1881 (neg2 b61) (neg2 b91) (neg2 b179)
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b99 : ¬ v 99 := u3x0 (d2958 v h) (neg2 b193) (neg2 b73)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b5 : v 5 := u3x2 h.g8.c1138 (neg2 b179) (neg2 b150)
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b147 : ¬ v 147 := u5x2 (d2384 v h) (neg2 b73) (neg2 b2) (neg2 b5) (neg2 b152)
  have b36 : ¬ v 36 := u4x2 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b38)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b142 : ¬ v 142 := u3x0 h.g6.c895 (neg2 b73) b36
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b29 : ¬ v 29 := u4x2 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b30)
  exact u3x3 h.g6.c908 (neg2 b144) (neg2 b86) b29

theorem d2976 (v : Nat → Prop) (h : Inputs v) : v 130 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b130 : ¬ v 130 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b193 : v 193 := u3x0 (d2957 v h) b130 (neg2 b73)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b15 : v 15 := u3x2 h.g9.c1227 (neg2 b193) (neg2 b140)
  have b5 : v 5 := u3x2 h.g8.c1138 (neg2 b179) (neg2 b150)
  have b99 : ¬ v 99 := u3x0 (d2958 v h) (neg2 b193) (neg2 b73)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b60 : ¬ v 60 := u3x0 (d2974 v h) b130 (neg2 b73)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b188 : ¬ v 188 := u4x3 h.g13.c1881 (neg2 b61) (neg2 b91) (neg2 b179)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b152 : ¬ v 152 := u3x0 (d2975 v h) b130 (neg2 b73)
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b24 : v 24 := u3x2 h.g7.c969 (neg2 b154) (neg2 b85)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b144 : ¬ v 144 := u3x0 h.g6.c907 (neg2 b85) b22
  have b147 : v 147 := u4x3 (d2466 v h) b148 (neg2 b145) b149
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b37 : v 37 := u3x2 h.g6.c926 (neg2 b147) (neg2 b73)
  have b36 : v 36 := u3x2 h.g6.c895 (neg2 b142) (neg2 b73)
  exact u4x4 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36) (neg2 b37)

theorem d2977 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 142 ∨ ¬ v 3 ∨ ¬ v 5 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b142 : v 142 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b90 : ¬ v 90 := u3x0 h.g4.c506 (neg2 b73) b37
  have b147 : ¬ v 147 := u3x0 h.g6.c926 (neg2 b73) b37
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b51 : ¬ v 51 := u3x1 h.g6.c890 (neg2 b142) b1
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b187 : ¬ v 187 := u4x0 (d2777 v h) (neg2 b61) (neg2 b91) (neg2 b73)
  have b192 : ¬ v 192 := u4x3 h.g13.c1911 (neg2 b61) (neg2 b95) (neg2 b179)
  have b191 : ¬ v 191 := u4x3 h.g13.c1910 (neg2 b61) (neg2 b95) (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1881 (neg2 b61) (neg2 b91) (neg2 b179)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b31 : v 31 := u3x2 h.g7.c970 (neg2 b154) (neg2 b86)
  exact u4x4 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b30) (neg2 b31)

theorem d2978 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ ¬ v 3 ∨ ¬ v 15 ∨ ¬ v 36 ∨ ¬ v 5 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b142 : v 142 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b37 : v 37 := u6x0 (d2977 v h) (neg2 b142) (neg2 b3) (neg2 b5) b152 (neg2 b73)
  have b16 : ¬ v 16 := u4x1 h.g2.c274 (neg2 b15) (neg2 b36) (neg2 b37)
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  exact u3x3 (d2269 v h) (neg2 b142) (neg2 b90) (neg2 b60)

theorem d2979 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 6 ∨ ¬ v 149 ∨ ¬ v 2 ∨ ¬ v 143 ∨ ¬ v 3 ∨ ¬ v 5 ∨ v 98 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b143 : v 143 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b85 : ¬ v 85 := u3x1 h.g6.c938 (neg2 b149) b23
  have b78 : ¬ v 78 := u3x1 h.g6.c900 (neg2 b143) b22
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  exact u3x3 (d2456 v h) b100 b99 b98

theorem d2980 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 16 ∨ ¬ v 143 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 5 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b143 : v 143 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b38 : ¬ v 38 := u4x3 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b37)
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b24 : ¬ v 24 := u8x0 (d2979 v h) (neg2 b6) (neg2 b149) (neg2 b2) (neg2 b143) (neg2 b3) (neg2 b5) b98
  have b78 : ¬ v 78 := u3x1 h.g4.c551 (neg2 b95) b24
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b87 : ¬ v 87 := u9x0 (d2927 v h) b108 (neg2 b145) (neg2 b36) (neg2 b37) (neg2 b90) (neg2 b32) (neg2 b100) (neg2 b77)
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  have b12 : v 12 := u3x2 h.g6.c818 (neg2 b132) (neg2 b69)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d2981 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 128 ∨ v 108 ∨ ¬ v 149 ∨ ¬ v 90 ∨ ¬ v 36 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b87 : ¬ v 87 := u9x0 (d2927 v h) b108 (neg2 b145) (neg2 b36) (neg2 b37) (neg2 b90) (neg2 b32) (neg2 b100) (neg2 b77)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b23 : v 23 := u3x2 h.g6.c938 (neg2 b149) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b9 : ¬ v 9 := u4x1 h.g0.c51 (neg2 b2) (neg2 b23) (neg2 b26)
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b33 : ¬ v 33 := u4x1 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b47)
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b160 : ¬ v 160 := u3x1 h.g8.c1140 (neg2 b179) b9
  have b127 : ¬ v 127 := u3x0 h.g5.c786 (neg2 b51) b9
  have b29 : ¬ v 29 := u5x2 (d2297 v h) (neg2 b73) (neg2 b30) (neg2 b90) (neg2 b60)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b247 : ¬ v 247 := u7x1 (d2385 v h) b33 b201 b128 (neg2 b86) b127 b198
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b34 : ¬ v 34 := u4x3 h.g0.c73 (neg2 b2) (neg2 b11) (neg2 b30)
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  exact u3x3 h.g12.c1777 (neg2 b248) (neg2 b130) b34

theorem d2982 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 99 ∨ v 117 ∨ v 167 ∨ ¬ v 88 ∨ ¬ v 90 ∨ ¬ v 143 ∨ ¬ v 15 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b143 : v 143 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b17 : ¬ v 17 := u4x0 h.g2.c306 (neg2 b18) (neg2 b45) (neg2 b46)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b31 : ¬ v 31 := u4x0 h.g3.c411 (neg2 b32) (neg2 b45) (neg2 b46)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b79 : ¬ v 79 := u3x1 h.g6.c901 (neg2 b143) b29
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b26 : ¬ v 26 := u4x1 h.g3.c370 (neg2 b24) (neg2 b45) (neg2 b47)
  have b19 : ¬ v 19 := u4x1 h.g2.c310 (neg2 b18) (neg2 b46) (neg2 b47)
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  have b216 : v 216 := u7x5 (d2948 v h) b26 (neg2 b90) b167 (neg2 b99) (neg2 b60) (neg2 b73)
  have b56 : ¬ v 56 := u3x1 h.g8.c1216 (neg2 b191) b19
  have b125 : ¬ v 125 := u3x1 h.g10.c1470 (neg2 b216) b26
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2983 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 143 ∨ ¬ v 3 ∨ ¬ v 15 ∨ ¬ v 36 ∨ ¬ v 5 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b143 : v 143 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b38 : ¬ v 38 := u4x3 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b37)
  have b44 : ¬ v 44 := u4x2 h.g1.c112 (neg2 b2) (neg2 b5) (neg2 b45)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b74 : ¬ v 74 := u3x1 h.g4.c507 (neg2 b90) b44
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b6 : ¬ v 6 := u7x0 (d2980 v h) b16 (neg2 b143) (neg2 b3) (neg2 b36) (neg2 b5) (neg2 b73)
  have b117 : ¬ v 117 := u3x0 h.g5.c725 (neg2 b69) b6
  have b100 : ¬ v 100 := u7x0 (d2981 v h) b128 b108 (neg2 b149) (neg2 b90) (neg2 b36) (neg2 b73)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b17 : ¬ v 17 := u4x0 h.g2.c306 (neg2 b18) (neg2 b45) (neg2 b46)
  have b32 : ¬ v 32 := u10x0 (d2982 v h) (neg2 b99) b117 b167 (neg2 b88) (neg2 b90) (neg2 b143) (neg2 b15) b152 (neg2 b73)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b26 : ¬ v 26 := u4x1 h.g3.c370 (neg2 b24) (neg2 b45) (neg2 b47)
  have b29 : ¬ v 29 := u5x2 (d2297 v h) (neg2 b73) (neg2 b30) (neg2 b90) (neg2 b60)
  have b31 : ¬ v 31 := u4x3 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b30)
  have b216 : v 216 := u7x5 (d2948 v h) b26 (neg2 b90) b167 (neg2 b99) (neg2 b60) (neg2 b73)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b125 : ¬ v 125 := u3x1 h.g10.c1470 (neg2 b216) b26
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  exact u3x3 h.g9.c1305 (neg2 b199) (neg2 b54) b31

theorem d2985 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 10 ∨ v 189 ∨ ¬ v 76 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b207 : ¬ v 207 := u3x0 h.g10.c1389 (neg2 b56) b10
  have b187 : ¬ v 187 := u3x0 h.g8.c1171 (neg2 b56) b10
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b12 : v 12 := u3x2 h.g8.c1179 (neg2 b188) (neg2 b130)
  have b208 : ¬ v 208 := u3x0 h.g10.c1393 (neg2 b110) b4
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b165 : ¬ v 165 := u3x1 h.g8.c1141 (neg2 b179) b11
  exact u2x2 h.g10.c1398 (neg2 b209) b165

theorem d2986 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 201 ∨ ¬ v 51 ∨ v 189 ∨ v 128 ∨ ¬ v 104 ∨ ¬ v 76 ∨ v 4 ∨ ¬ v 45 ∨ ¬ v 5 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b9 : ¬ v 9 := u4x1 h.g1.c118 (neg2 b5) (neg2 b45) (neg2 b47)
  have b10 : ¬ v 10 := u4x1 h.g2.c223 (neg2 b6) (neg2 b45) (neg2 b47)
  have b127 : ¬ v 127 := u3x0 h.g5.c786 (neg2 b51) b9
  have b56 : ¬ v 56 := u7x0 (d2985 v h) b10 b189 (neg2 b76) b4 (neg2 b5) (neg2 b73)
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b34 : v 34 := u3x2 h.g9.c1314 (neg2 b200) (neg2 b130)
  have b129 : v 129 := u4x3 (d2462 v h) b127 b128 (neg2 b125)
  have b208 : ¬ v 208 := u3x0 h.g10.c1396 (neg2 b125) b10
  have b188 : ¬ v 188 := u3x0 h.g8.c1178 (neg2 b125) b10
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b40)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b165 : ¬ v 165 := u3x1 h.g12.c1822 (neg2 b253) b41
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d2987 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 172 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 5 ∨ ¬ v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : v 13 := u3x2 h.g8.c1142 (neg2 b179) (neg2 b170)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  exact u3x3 h.g7.c1085 (neg2 b173) (neg2 b76) b14

theorem d2988 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 211 ∨ v 207 ∨ ¬ v 187 ∨ v 167 ∨ v 17 ∨ v 153 ∨ ¬ v 76 ∨ ¬ v 3 ∨ ¬ v 15 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b8 : v 8 := u4x0 (d2799 v h) (neg2 b187) (neg2 b208) (neg2 b73)
  have b115 : ¬ v 115 := u3x1 h.g10.c1431 (neg2 b212) b17
  have b120 : ¬ v 120 := u5x0 (d2574 v h) (neg2 b208) (neg2 b212) (neg2 b15) (neg2 b3)
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : ¬ v 55 := u3x1 h.g8.c1215 (neg2 b191) b18
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d2989 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 15 ∨ ¬ v 36 ∨ ¬ v 5 ∨ v 144 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b142 : ¬ v 142 := u7x0 (d2978 v h) (neg2 b3) (neg2 b15) (neg2 b36) (neg2 b5) b152 (neg2 b73)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b16 : v 16 := u8x0 (d2983 v h) (neg2 b143) (neg2 b3) (neg2 b15) (neg2 b36) (neg2 b5) b152 (neg2 b73)
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b37 : ¬ v 37 := u4x3 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36)
  have b90 : ¬ v 90 := u3x0 h.g4.c506 (neg2 b73) b37
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b43 : ¬ v 43 := u4x2 h.g2.c295 (neg2 b15) (neg2 b16) (neg2 b44)
  have b2 : ¬ v 2 := u4x0 h.g1.c112 (neg2 b5) (neg2 b44) (neg2 b45)
  have b17 : ¬ v 17 := u4x1 h.g2.c301 (neg2 b16) (neg2 b44) (neg2 b45)
  have b61 : ¬ v 61 := u3x0 h.g4.c474 (neg2 b81) b43
  have b145 : ¬ v 145 := u3x1 h.g8.c1137 (neg2 b179) b2
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b112 : ¬ v 112 := u3x0 h.g5.c693 (neg2 b51) b2
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b170 : ¬ v 170 := u6x0 (d2987 v h) b172 (neg2 b6) (neg2 b76) (neg2 b5) (neg2 b179)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b88 : v 88 := u12x0 (d2988 v h) b211 b207 (neg2 b187) b167 b17 b153 (neg2 b76) (neg2 b3) (neg2 b15) b152 (neg2 b73)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b9 : ¬ v 9 := u4x1 h.g1.c118 (neg2 b5) (neg2 b45) (neg2 b47)
  have b201 : v 201 := u11x1 (d2986 v h) (neg2 b47) (neg2 b51) b189 b128 (neg2 b104) (neg2 b76) b4 (neg2 b45) (neg2 b5) (neg2 b73)
  have b160 : ¬ v 160 := u3x1 h.g8.c1140 (neg2 b179) b9
  exact u2x2 h.g9.c1316 (neg2 b201) b160

theorem d2990 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 5 ∨ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b172 : ¬ v 172 := u4x0 (d2787 v h) (neg2 b1) (neg2 b60) (neg2 b73)
  have b170 : ¬ v 170 := u6x0 (d2987 v h) b172 (neg2 b6) (neg2 b76) (neg2 b5) (neg2 b179)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b48 : v 48 := u3x2 h.g6.c822 (neg2 b132) (neg2 b74)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  exact u4x4 h.g1.c110 (neg2 b1) (neg2 b11) (neg2 b43) (neg2 b48)

theorem d2991 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 5 ∨ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u4x0 (d2990 v h) (neg2 b5) b144 (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b90 : ¬ v 90 := u3x1 (d2269 v h) (neg2 b142) (neg2 b60)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  exact u3x3 h.g4.c550 (neg2 b95) (neg2 b76) b6

theorem d2992 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 144 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b3 : v 3 := u4x0 (d2990 v h) (neg2 b5) b144 (neg2 b73)
  have b15 : v 15 := u4x0 (d2991 v h) (neg2 b5) b144 (neg2 b73)
  have b36 : ¬ v 36 := u7x2 (d2989 v h) (neg2 b3) (neg2 b15) (neg2 b5) b144 b152 (neg2 b73)
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b142 : ¬ v 142 := u3x0 h.g6.c895 (neg2 b73) b36
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b43 : v 43 := u3x2 h.g4.c474 (neg2 b61) (neg2 b81)
  exact u4x4 h.g2.c295 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d2993 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 199 ∨ v 129 ∨ v 128 ∨ ¬ v 51 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b160 : ¬ v 160 := u3x1 h.g8.c1140 (neg2 b179) b9
  have b127 : ¬ v 127 := u3x0 h.g5.c786 (neg2 b51) b9
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b125 : ¬ v 125 := u4x2 (d2462 v h) b127 b128 b129
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u2x2 h.g9.c1309 (neg2 b200) b125

theorem d2994 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 2 ∨ ¬ v 45 ∨ ¬ v 3 ∨ ¬ v 15 ∨ ¬ v 91 ∨ v 5 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b145 : ¬ v 145 := u3x1 h.g8.c1137 (neg2 b179) b2
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b75 : ¬ v 75 := u3x1 h.g4.c549 (neg2 b95) b5
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b112 : ¬ v 112 := u3x0 h.g5.c693 (neg2 b51) b2
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b43 : ¬ v 43 := u4x2 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b45)
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b37 : ¬ v 37 := u4x3 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b150 : ¬ v 150 := u3x1 h.g8.c1138 (neg2 b179) b5
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b115 : ¬ v 115 := u4x3 (d2460 v h) b119 b118 b117
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b88 : v 88 := u12x0 (d2988 v h) b211 b207 (neg2 b187) b167 b17 b153 (neg2 b76) (neg2 b3) (neg2 b15) b152 (neg2 b73)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b10 : ¬ v 10 := u4x1 h.g2.c223 (neg2 b6) (neg2 b45) (neg2 b47)
  have b56 : ¬ v 56 := u3x1 h.g8.c1171 (neg2 b187) b10
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b9 : v 9 := u6x0 (d2993 v h) b199 b129 b128 (neg2 b51) (neg2 b73)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b9) (neg2 b11) (neg2 b47)
  have b256 : ¬ v 256 := u3x0 h.g13.c1852 (neg2 b130) b48
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b14 : v 14 := u3x2 h.g8.c1173 (neg2 b187) (neg2 b58)
  have b21 : v 21 := u3x2 h.g8.c1218 (neg2 b191) (neg2 b58)
  exact u4x4 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d2996 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 15 ∨ ¬ v 76 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b14 : v 14 := u3x2 h.g7.c1085 (neg2 b173) (neg2 b76)
  exact u4x4 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d2997 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 3 ∨ ¬ v 15 ∨ ¬ v 91 ∨ v 5 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b75 : ¬ v 75 := u3x1 h.g4.c549 (neg2 b95) b5
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b37 : ¬ v 37 := u4x3 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b150 : ¬ v 150 := u3x1 h.g8.c1138 (neg2 b179) b5
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b43 : ¬ v 43 := u4x2 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b45)
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b2 : v 2 := u9x1 (d2994 v h) b87 (neg2 b45) (neg2 b3) (neg2 b15) (neg2 b91) b5 b152 (neg2 b73)
  have b115 : ¬ v 115 := u4x3 (d2460 v h) b119 b118 b117
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b88 : v 88 := u12x0 (d2988 v h) b211 b207 (neg2 b187) b167 b17 b153 (neg2 b76) (neg2 b3) (neg2 b15) b152 (neg2 b73)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b10 : ¬ v 10 := u4x1 h.g2.c223 (neg2 b6) (neg2 b45) (neg2 b47)
  have b9 : ¬ v 9 := u4x1 h.g1.c114 (neg2 b2) (neg2 b44) (neg2 b47)
  have b56 : ¬ v 56 := u3x1 h.g8.c1171 (neg2 b187) b10
  have b199 : v 199 := u6x1 (d2993 v h) b9 b129 b128 (neg2 b51) (neg2 b73)
  exact u2x2 h.g9.c1301 (neg2 b199) b56

theorem d2998 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 15 ∨ ¬ v 91 ∨ v 144 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b5 : ¬ v 5 := u4x0 (d2992 v h) b144 b152 (neg2 b73)
  have b75 : ¬ v 75 := u3x1 h.g4.c549 (neg2 b95) b5
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b81 : ¬ v 81 := u7x0 (d2997 v h) (neg2 b3) (neg2 b15) (neg2 b91) b5 b152 (neg2 b73)
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b172 : ¬ v 172 := u4x0 (d2787 v h) (neg2 b1) (neg2 b60) (neg2 b73)
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b48 : v 48 := u3x2 h.g6.c822 (neg2 b132) (neg2 b74)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  exact u4x4 h.g1.c110 (neg2 b1) (neg2 b11) (neg2 b43) (neg2 b48)

theorem d2999 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 91 ∨ v 144 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b5 : ¬ v 5 := u4x0 (d2992 v h) b144 b152 (neg2 b73)
  have b75 : ¬ v 75 := u3x1 h.g4.c549 (neg2 b95) b5
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b3 : ¬ v 3 := u6x0 (d2998 v h) (neg2 b15) (neg2 b91) b144 b152 (neg2 b73)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b172 : ¬ v 172 := u4x0 (d2787 v h) (neg2 b1) (neg2 b60) (neg2 b73)
  have b44 : ¬ v 44 := u4x3 h.g2.c295 (neg2 b15) (neg2 b16) (neg2 b43)
  have b81 : ¬ v 81 := u3x1 h.g4.c514 (neg2 b91) b44
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b48 : v 48 := u3x2 h.g6.c822 (neg2 b132) (neg2 b74)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  exact u4x4 h.g1.c110 (neg2 b1) (neg2 b11) (neg2 b43) (neg2 b48)

theorem d3000 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 43 ∨ ¬ v 1 ∨ ¬ v 74 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u3x2 h.g6.c822 (neg2 b132) (neg2 b74)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  exact u4x4 h.g1.c110 (neg2 b1) (neg2 b11) (neg2 b43) (neg2 b48)

theorem d3002 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 199 ∨ v 17 ∨ v 154 ∨ ¬ v 86 ∨ v 117 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b54 : ¬ v 54 := u3x1 h.g9.c1305 (neg2 b199) b31
  have b191 : v 191 := u8x1 (d2478 v h) b17 b119 (neg2 b77) b152 b117 b154 b190
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d3003 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 144 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u4x0 (d2992 v h) b144 b152 (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b75 : ¬ v 75 := u3x1 h.g4.c549 (neg2 b95) b5
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b15 : ¬ v 15 := u5x0 (d2999 v h) (neg2 b91) b144 b152 (neg2 b73)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b172 : ¬ v 172 := u4x0 (d2787 v h) (neg2 b1) (neg2 b60) (neg2 b73)
  have b132 : ¬ v 132 := u5x0 (d3000 v h) (neg2 b43) (neg2 b1) (neg2 b74) (neg2 b51)
  have b134 : v 134 := u3x0 (d2463 v h) (neg2 b130) b132
  have b87 : v 87 := u2x1 h.g6.c831 (neg2 b134)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b9 : ¬ v 9 := u4x1 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b40)
  have b47 : ¬ v 47 := u4x3 h.g3.c424 (neg2 b36) (neg2 b40) (neg2 b43)
  have b13 : v 13 := u3x2 h.g8.c1142 (neg2 b179) (neg2 b170)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b160 : ¬ v 160 := u3x1 h.g8.c1140 (neg2 b179) b9
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b14 : v 14 := u3x2 h.g7.c1085 (neg2 b173) (neg2 b76)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b228 : v 228 := u4x1 (d2473 v h) b227 b226 (neg2 b81)
  have b2 : ¬ v 2 := u4x0 h.g0.c32 (neg2 b13) (neg2 b16) (neg2 b21)
  have b17 : ¬ v 17 := u4x2 h.g1.c141 (neg2 b6) (neg2 b14) (neg2 b21)
  have b125 : ¬ v 125 := u3x1 h.g11.c1582 (neg2 b228) b47
  have b145 : ¬ v 145 := u3x1 h.g8.c1137 (neg2 b179) b2
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b31 : v 31 := u8x0 (d3002 v h) (neg2 b199) b17 b154 (neg2 b86) b117 b152 (neg2 b73)
  have b30 : ¬ v 30 := u4x0 h.g3.c406 (neg2 b31) (neg2 b44) (neg2 b45)
  have b12 : ¬ v 12 := u4x1 h.g1.c182 (neg2 b6) (neg2 b31) (neg2 b34)
  have b53 : ¬ v 53 := u3x1 h.g9.c1304 (neg2 b199) b30
  have b188 : ¬ v 188 := u3x0 h.g8.c1179 (neg2 b130) b12
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  exact u2x2 h.g8.c1181 (neg2 b189) b145

theorem d3006 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 172 ∨ ¬ v 15 ∨ ¬ v 189 ∨ ¬ v 3 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b14 : v 14 := u3x2 h.g8.c1187 (neg2 b189) (neg2 b170)
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  exact u4x4 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d3009 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 199 ∨ v 144 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b5 : ¬ v 5 := u4x0 (d2992 v h) b144 b152 (neg2 b73)
  have b75 : ¬ v 75 := u3x1 h.g4.c549 (neg2 b95) b5
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b91 : ¬ v 91 := u4x0 (d3003 v h) b144 b152 (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b16 : ¬ v 16 := u4x1 h.g2.c274 (neg2 b15) (neg2 b36) (neg2 b37)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b100 : ¬ v 100 := u7x0 (d2981 v h) b128 b108 (neg2 b149) (neg2 b90) (neg2 b36) (neg2 b73)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b8 : ¬ v 8 := u4x1 h.g1.c129 (neg2 b3) (neg2 b15) (neg2 b18)
  have b43 : ¬ v 43 := u4x2 h.g2.c297 (neg2 b15) (neg2 b18) (neg2 b46)
  have b122 : ¬ v 122 := u3x0 h.g5.c756 (neg2 b69) b8
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b32 : ¬ v 32 := u10x0 (d2982 v h) (neg2 b99) b117 b167 (neg2 b88) (neg2 b90) (neg2 b143) (neg2 b15) b152 (neg2 b73)
  have b170 : ¬ v 170 := u6x0 (d3006 v h) b172 (neg2 b15) (neg2 b189) (neg2 b3) (neg2 b77)
  have b55 : ¬ v 55 := u3x1 h.g9.c1306 (neg2 b199) b32
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b124 : ¬ v 124 := u2x0 h.g5.c768 b87
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  exact u4x4 (d2461 v h) b124 (neg2 b120) b123 b122

theorem d3010 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 144 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b5 : ¬ v 5 := u4x0 (d2992 v h) b144 b152 (neg2 b73)
  have b75 : ¬ v 75 := u3x1 h.g4.c549 (neg2 b95) b5
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b91 : ¬ v 91 := u4x0 (d3003 v h) b144 b152 (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b16 : ¬ v 16 := u4x1 h.g2.c274 (neg2 b15) (neg2 b36) (neg2 b37)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b150 : ¬ v 150 := u3x1 h.g8.c1138 (neg2 b179) b5
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b80 : v 80 := u5x0 (d3009 v h) (neg2 b199) b144 b152 (neg2 b73)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b20 : ¬ v 20 := u4x3 h.g1.c131 (neg2 b3) (neg2 b12) (neg2 b15)
  have b192 : ¬ v 192 := u3x0 h.g8.c1224 (neg2 b130) b20
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b19 : v 19 := u3x2 h.g8.c1216 (neg2 b191) (neg2 b56)
  have b31 : v 31 := u3x2 h.g9.c1305 (neg2 b199) (neg2 b54)
  have b40 : ¬ v 40 := u4x3 h.g2.c277 (neg2 b15) (neg2 b19) (neg2 b36)
  have b30 : ¬ v 30 := u4x0 h.g3.c385 (neg2 b31) (neg2 b37) (neg2 b38)
  have b103 : ¬ v 103 := u3x0 h.g4.c633 (neg2 b80) b40
  have b86 : ¬ v 86 := u3x1 h.g6.c939 (neg2 b149) b30
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  exact u2x2 h.g4.c635 (neg2 b104) b86

theorem d3011 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 199 ∨ ¬ v 149 ∨ ¬ v 189 ∨ ¬ v 143 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b143 : v 143 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b160 : ¬ v 160 := u5x0 (d2764 v h) (neg2 b189) (neg2 b225) (neg2 b36) (neg2 b3)
  have b11 : v 11 := u3x2 h.g8.c1141 (neg2 b179) (neg2 b165)
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b34 : v 34 := u3x2 h.g9.c1314 (neg2 b200) (neg2 b130)
  have b30 : ¬ v 30 := u4x2 h.g0.c73 (neg2 b2) (neg2 b11) (neg2 b34)
  have b29 : ¬ v 29 := u4x2 h.g1.c173 (neg2 b3) (neg2 b12) (neg2 b34)
  have b86 : ¬ v 86 := u3x1 h.g6.c939 (neg2 b149) b30
  have b79 : ¬ v 79 := u3x1 h.g6.c901 (neg2 b143) b29
  have b104 : ¬ v 104 := u2x0 h.g4.c635 b86
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  exact u3x3 (d2457 v h) b103 b104 b102

theorem d3012 (v : Nat → Prop) (h : Inputs v) : v 144 ∨ v 152 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : ¬ v 144 := fun z => rejected (Or.inl z)
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b5 : ¬ v 5 := u4x0 (d2992 v h) b144 b152 (neg2 b73)
  have b75 : ¬ v 75 := u3x1 h.g4.c549 (neg2 b95) b5
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b117 : ¬ v 117 := u3x0 h.g5.c724 (neg2 b51) b5
  have b91 : ¬ v 91 := u4x0 (d3003 v h) b144 b152 (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b16 : ¬ v 16 := u4x1 h.g2.c274 (neg2 b15) (neg2 b36) (neg2 b37)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b199 : ¬ v 199 := u4x0 (d3010 v h) b144 b152 (neg2 b73)
  have b225 : ¬ v 225 := u9x0 (d3011 v h) b199 (neg2 b149) (neg2 b189) (neg2 b143) (neg2 b3) (neg2 b2) (neg2 b36) (neg2 b73)
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b100 : ¬ v 100 := u7x0 (d2981 v h) b128 b108 (neg2 b149) (neg2 b90) (neg2 b36) (neg2 b73)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b22 : v 22 := u3x2 h.g6.c900 (neg2 b143) (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g1.c129 (neg2 b3) (neg2 b15) (neg2 b18)
  have b25 : ¬ v 25 := u4x1 h.g3.c369 (neg2 b24) (neg2 b45) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g2.c297 (neg2 b15) (neg2 b18) (neg2 b46)
  have b23 : ¬ v 23 := u4x1 h.g3.c337 (neg2 b22) (neg2 b36) (neg2 b37)
  have b122 : ¬ v 122 := u3x0 h.g5.c756 (neg2 b69) b8
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b217 : ¬ v 217 := u3x0 h.g10.c1474 (neg2 b145) b23
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b32 : ¬ v 32 := u10x0 (d2982 v h) (neg2 b99) b117 b167 (neg2 b88) (neg2 b90) (neg2 b143) (neg2 b15) b152 (neg2 b73)
  have b170 : ¬ v 170 := u6x0 (d3006 v h) b172 (neg2 b15) (neg2 b189) (neg2 b3) (neg2 b77)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b132 : v 132 := u8x4 (d2252 v h) b87 b217 b197 b122 b25 (neg2 b78) (neg2 b69)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b9 : v 9 := u6x0 (d2993 v h) b199 b129 b128 (neg2 b51) (neg2 b73)
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b33 : ¬ v 33 := u4x3 h.g0.c72 (neg2 b2) (neg2 b9) (neg2 b30)
  have b29 : ¬ v 29 := u5x2 (d2297 v h) (neg2 b73) (neg2 b30) (neg2 b90) (neg2 b60)
  have b34 : ¬ v 34 := u4x3 h.g0.c73 (neg2 b2) (neg2 b11) (neg2 b30)
  exact u7x7 (d2338 v h) b57 b34 b225 b33 b29 (neg2 b86) (neg2 b90)

theorem d3013 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 189 ∨ ¬ v 149 ∨ ¬ v 36 ∨ ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b36)
  have b90 : ¬ v 90 := u3x0 h.g4.c506 (neg2 b73) b37
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b192 : ¬ v 192 := u4x3 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b189)
  have b191 : ¬ v 191 := u4x3 h.g13.c2000 (neg2 b91) (neg2 b95) (neg2 b189)
  have b15 : ¬ v 15 := u4x0 h.g2.c253 (neg2 b16) (neg2 b29) (neg2 b30)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  exact u3x3 h.g9.c1227 (neg2 b193) (neg2 b140) b15

theorem d3014 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 199 ∨ ¬ v 149 ∨ v 128 ∨ ¬ v 36 ∨ ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b86 : ¬ v 86 := u6x0 (d3013 v h) (neg2 b189) (neg2 b149) (neg2 b36) (neg2 b144) (neg2 b73)
  have b104 : ¬ v 104 := u2x0 h.g4.c635 b86
  have b135 : ¬ v 135 := u2x1 (d2711 v h) b104
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b91 : ¬ v 91 := u2x1 (d2417 v h) (neg2 b103)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b173 : ¬ v 173 := u5x0 (d2816 v h) (neg2 b18) (neg2 b79) (neg2 b32) (neg2 b77)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b9 : v 9 := u6x0 (d2993 v h) b199 b129 b128 (neg2 b51) (neg2 b73)
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  have b12 : v 12 := u3x2 h.g6.c818 (neg2 b132) (neg2 b69)
  have b10 : ¬ v 10 := u4x2 h.g0.c19 (neg2 b9) (neg2 b11) (neg2 b12)
  have b160 : ¬ v 160 := u3x1 h.g8.c1185 (neg2 b189) b10
  have b127 : ¬ v 127 := u3x0 h.g5.c787 (neg2 b69) b10
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b125 : ¬ v 125 := u4x2 (d2462 v h) b127 b128 b129
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u2x2 h.g9.c1309 (neg2 b200) b125

theorem d3015 (v : Nat → Prop) (h : Inputs v) : v 104 ∨ v 189 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : ¬ v 104 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b91 : ¬ v 91 := u2x1 (d2417 v h) (neg2 b103)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3016 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 58 ∨ ¬ v 212 ∨ v 193 ∨ ¬ v 91 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b115 : ¬ v 115 := u3x1 h.g10.c1431 (neg2 b212) b17
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b21 : v 21 := u3x2 h.g8.c1218 (neg2 b191) (neg2 b58)
  have b14 : v 14 := u3x2 h.g8.c1173 (neg2 b187) (neg2 b58)
  exact u4x4 h.g1.c144 (neg2 b8) (neg2 b14) (neg2 b18) (neg2 b21)

theorem d3017 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 149 ∨ v 128 ∨ ¬ v 36 ∨ ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b189 : ¬ v 189 := u7x0 (d3014 v h) b199 (neg2 b149) b128 (neg2 b36) (neg2 b144) (neg2 b73)
  have b104 : v 104 := u3x0 (d3015 v h) b189 (neg2 b73)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b36)
  have b90 : ¬ v 90 := u3x0 h.g4.c506 (neg2 b73) b37
  have b87 : ¬ v 87 := u3x1 h.g6.c940 (neg2 b149) b37
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b15 : ¬ v 15 := u4x0 h.g2.c253 (neg2 b16) (neg2 b29) (neg2 b30)
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b9 : v 9 := u6x0 (d2993 v h) b199 b129 b128 (neg2 b51) (neg2 b73)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b9) (neg2 b11) (neg2 b47)
  have b256 : ¬ v 256 := u3x0 h.g13.c1852 (neg2 b130) b48
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b99 : ¬ v 99 := u6x0 (d3016 v h) (neg2 b58) (neg2 b212) b193 (neg2 b91) (neg2 b73)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b23 : v 23 := u3x2 h.g6.c938 (neg2 b149) (neg2 b85)
  have b22 : v 22 := u3x2 h.g6.c907 (neg2 b144) (neg2 b85)
  exact u4x4 h.g2.c316 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d3018 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 149 ∨ ¬ v 144 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b23 : v 23 := u3x2 h.g6.c938 (neg2 b149) (neg2 b85)
  have b22 : v 22 := u3x2 h.g6.c907 (neg2 b144) (neg2 b85)
  exact u4x4 h.g2.c316 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d3019 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 199 ∨ ¬ v 149 ∨ ¬ v 36 ∨ ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b36)
  have b15 : ¬ v 15 := u4x0 h.g2.c253 (neg2 b16) (neg2 b29) (neg2 b30)
  have b87 : ¬ v 87 := u3x1 h.g6.c940 (neg2 b149) b37
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b85 : ¬ v 85 := u4x0 (d3018 v h) (neg2 b86) (neg2 b149) (neg2 b144)
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30)
  have b115 : ¬ v 115 := u3x1 h.g10.c1431 (neg2 b212) b17
  have b54 : ¬ v 54 := u3x1 h.g9.c1305 (neg2 b199) b31
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d3020 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ v 80 ∨ ¬ v 36 ∨ ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b199 : v 199 := u6x0 (d3017 v h) (neg2 b149) b128 (neg2 b36) (neg2 b144) (neg2 b73)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b91 : ¬ v 91 := u6x0 (d3019 v h) (neg2 b199) (neg2 b149) (neg2 b36) (neg2 b144) (neg2 b73)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b100 : ¬ v 100 := u7x0 (d2981 v h) b128 b108 (neg2 b149) (neg2 b90) (neg2 b36) (neg2 b73)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b86 : ¬ v 86 := u6x0 (d3013 v h) (neg2 b189) (neg2 b149) (neg2 b36) (neg2 b144) (neg2 b73)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b193 : ¬ v 193 := u3x1 (d2958 v h) (neg2 b99) (neg2 b73)
  have b104 : ¬ v 104 := u2x0 h.g4.c635 b86
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b135 : ¬ v 135 := u2x1 (d2711 v h) b104
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b192 : ¬ v 192 := u4x2 h.g13.c2119 (neg2 b95) (neg2 b103) (neg2 b199)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b47 : v 47 := u3x2 h.g13.c1844 (neg2 b255) (neg2 b56)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b45 : ¬ v 45 := u4x2 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b47)
  exact u3x3 h.g13.c1842 (neg2 b255) (neg2 b54) b45

theorem d3021 (v : Nat → Prop) (h : Inputs v) : v 104 ∨ ¬ v 99 ∨ v 149 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : ¬ v 104 := fun z => rejected (Or.inl z)
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b189 : v 189 := u3x1 (d3015 v h) b104 (neg2 b73)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b91 : ¬ v 91 := u2x1 (d2417 v h) (neg2 b103)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  have b30 : v 30 := u3x2 h.g6.c932 (neg2 b148) (neg2 b79)
  exact u4x4 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30) (neg2 b32)

theorem d3022 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 29 ∨ ¬ v 47 ∨ ¬ v 99 ∨ ¬ v 60 ∨ v 149 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b104 : v 104 := u4x0 (d3021 v h) (neg2 b99) b149 (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b30 : ¬ v 30 := u5x1 (d2297 v h) (neg2 b73) (neg2 b29) (neg2 b90) (neg2 b60)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  have b23 : v 23 := u3x2 h.g6.c931 (neg2 b148) (neg2 b78)
  have b74 : ¬ v 74 := u5x2 (d2324 v h) (neg2 b77) (neg2 b148) (neg2 b104) (neg2 b90)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b26 : ¬ v 26 := u4x1 h.g3.c370 (neg2 b24) (neg2 b45) (neg2 b47)
  have b216 : v 216 := u7x5 (d2948 v h) b26 (neg2 b90) b167 (neg2 b99) (neg2 b60) (neg2 b73)
  have b125 : ¬ v 125 := u3x1 h.g10.c1470 (neg2 b216) b26
  have b120 : ¬ v 120 := u3x1 h.g10.c1469 (neg2 b216) b25
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g9.c1261 (neg2 b195) (neg2 b56) b26

theorem d3023 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b195 : ¬ v 195 := u4x3 h.g13.c2030 (neg2 b91) (neg2 b99) (neg2 b189)
  have b196 : ¬ v 196 := u4x3 h.g13.c2031 (neg2 b91) (neg2 b99) (neg2 b189)
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d3024 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 189 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 23 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b27 : v 27 := u3x2 h.g9.c1269 (neg2 b196) (neg2 b130)
  have b216 : ¬ v 216 := u3x0 h.g10.c1469 (neg2 b120) b25
  have b12 : ¬ v 12 := u4x1 h.g1.c161 (neg2 b6) (neg2 b24) (neg2 b27)
  have b188 : ¬ v 188 := u3x0 h.g8.c1179 (neg2 b130) b12
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b57 : ¬ v 57 := u3x1 h.g8.c1172 (neg2 b187) b12
  have b215 : ¬ v 215 := u2x0 h.g10.c1457 b57
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b165 : v 165 := u2x1 h.g10.c1472 (neg2 b217)
  have b22 : v 22 := u3x2 h.g10.c1473 (neg2 b217) (neg2 b140)
  have b30 : ¬ v 30 := u4x3 h.g2.c316 (neg2 b22) (neg2 b23) (neg2 b29)
  have b34 : ¬ v 34 := u4x3 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b29)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b200 : ¬ v 200 := u3x0 h.g9.c1314 (neg2 b130) b34
  have b201 : ¬ v 201 := u3x0 h.g9.c1321 (neg2 b165) b34
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3025 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ v 207 ∨ v 211 ∨ v 215 ∨ ¬ v 8 ∨ ¬ v 23 ∨ ¬ v 16 ∨ ¬ v 76 ∨ ¬ v 18 ∨ ¬ v 78 ∨ ¬ v 51 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b26 : ¬ v 26 := u14x0 (d2438 v h) b207 b211 (neg2 b18) (neg2 b16) (neg2 b24) (neg2 b77) (neg2 b8) (neg2 b23) (neg2 b76) (neg2 b6) (neg2 b140) (neg2 b125) (neg2 b51)
  have b216 : ¬ v 216 := u3x0 h.g10.c1470 (neg2 b125) b26
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b22 : v 22 := u3x2 h.g10.c1473 (neg2 b217) (neg2 b140)
  have b3 : ¬ v 3 := u4x0 h.g1.c149 (neg2 b6) (neg2 b22) (neg2 b24)
  have b15 : ¬ v 15 := u4x0 h.g2.c232 (neg2 b16) (neg2 b22) (neg2 b23)
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b10 : v 10 := u3x2 h.g10.c1396 (neg2 b208) (neg2 b125)
  have b19 : v 19 := u3x2 h.g10.c1433 (neg2 b212) (neg2 b125)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d3026 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 160 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 24 ∨ ¬ v 88 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b217 : v 217 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b165 : v 165 := u2x1 h.g10.c1472 (neg2 b217)
  have b26 : v 26 := u3x2 h.g11.c1477 (neg2 b217) (neg2 b160)
  have b11 : v 11 := u3x2 h.g8.c1141 (neg2 b179) (neg2 b165)
  have b45 : ¬ v 45 := u4x2 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b47)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b9) (neg2 b11) (neg2 b47)
  have b255 : ¬ v 255 := u3x0 h.g13.c1842 (neg2 b54) b45
  have b256 : ¬ v 256 := u3x0 h.g13.c1852 (neg2 b130) b48
  exact u4x4 (d2475 v h) (neg2 b88) b255 b256 b254

theorem d3028 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 216 ∨ ¬ v 9 ∨ v 207 ∨ ¬ v 76 ∨ ¬ v 47 ∨ ¬ v 24 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b48 : v 48 := u3x2 h.g13.c1852 (neg2 b256) (neg2 b130)
  have b28 : v 28 := u3x2 h.g10.c1471 (neg2 b216) (neg2 b135)
  have b11 : ¬ v 11 := u4x1 h.g1.c124 (neg2 b9) (neg2 b47) (neg2 b48)
  have b14 : ¬ v 14 := u4x1 h.g1.c162 (neg2 b6) (neg2 b24) (neg2 b28)
  have b165 : ¬ v 165 := u3x1 h.g8.c1141 (neg2 b179) b11
  have b208 : ¬ v 208 := u3x0 h.g10.c1397 (neg2 b135) b14
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d3029 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 53 ∨ ¬ v 55 ∨ ¬ v 16 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u3x2 h.g13.c1841 (neg2 b255) (neg2 b53)
  have b46 : v 46 := u3x2 h.g13.c1843 (neg2 b255) (neg2 b55)
  exact u4x4 h.g2.c302 (neg2 b16) (neg2 b18) (neg2 b44) (neg2 b46)

theorem d3030 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 256 ∨ v 207 ∨ ¬ v 54 ∨ v 215 ∨ ¬ v 76 ∨ ¬ v 47 ∨ ¬ v 78 ∨ ¬ v 88 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b217 : ¬ v 217 := u7x0 (d3026 v h) (neg2 b160) (neg2 b54) (neg2 b47) (neg2 b24) (neg2 b88) (neg2 b73)
  have b216 : ¬ v 216 := u8x1 (d3028 v h) (neg2 b256) (neg2 b9) b207 (neg2 b76) (neg2 b47) (neg2 b24) (neg2 b73)
  exact u5x5 h.g10.c1442 (neg2 b78) b214 b215 b216 b217

theorem d3031 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ v 149 ∨ ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b193 : ¬ v 193 := u3x1 (d2958 v h) (neg2 b99) (neg2 b73)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b104 : v 104 := u4x0 (d3021 v h) (neg2 b99) b149 (neg2 b73)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b90 : ¬ v 90 := u7x0 (d3022 v h) (neg2 b29) (neg2 b47) (neg2 b99) (neg2 b60) b149 (neg2 b73)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b189 : ¬ v 189 := u4x0 (d3023 v h) (neg2 b91) (neg2 b99) (neg2 b73)
  have b196 : ¬ v 196 := u8x0 (d3024 v h) b189 b25 (neg2 b6) (neg2 b23) (neg2 b29) (neg2 b78) (neg2 b73)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b192 : ¬ v 192 := u4x2 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b195)
  have b188 : ¬ v 188 := u4x2 h.g13.c2029 (neg2 b91) (neg2 b99) (neg2 b195)
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b125 : ¬ v 125 := u12x0 (d3025 v h) b207 b211 b215 (neg2 b8) (neg2 b23) (neg2 b16) (neg2 b76) (neg2 b18) (neg2 b78) (neg2 b51) (neg2 b73)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b255 : ¬ v 255 := u5x0 (d3029 v h) (neg2 b53) (neg2 b55) (neg2 b16) (neg2 b18)
  have b256 : v 256 := u4x2 (d2475 v h) (neg2 b88) b255 b254
  have b160 : ¬ v 160 := u10x0 (d3030 v h) (neg2 b256) b207 (neg2 b54) b215 (neg2 b76) (neg2 b47) (neg2 b78) (neg2 b88) (neg2 b73)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b30 : v 30 := u3x2 h.g9.c1304 (neg2 b199) (neg2 b53)
  have b32 : v 32 := u3x2 h.g9.c1306 (neg2 b199) (neg2 b55)
  exact u4x4 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30) (neg2 b32)

theorem d3032 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 132 ∨ ¬ v 29 ∨ ¬ v 47 ∨ ¬ v 86 ∨ ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 32 ∨ v 138 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b227 : ¬ v 227 := u2x0 h.g11.c1569 b57
  have b33 : ¬ v 33 := u4x1 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b47)
  have b43 : ¬ v 43 := u4x2 h.g3.c361 (neg2 b22) (neg2 b26) (neg2 b47)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b48 : v 48 := u3x2 h.g13.c1852 (neg2 b256) (neg2 b130)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b34 : ¬ v 34 := u4x1 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b48)
  have b27 : ¬ v 27 := u4x1 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b58 : ¬ v 58 := u2x1 h.g6.c848 (neg2 b137)
  have b200 : ¬ v 200 := u3x0 h.g9.c1314 (neg2 b130) b34
  have b248 : ¬ v 248 := u3x0 h.g12.c1777 (neg2 b130) b34
  have b196 : ¬ v 196 := u3x0 h.g9.c1269 (neg2 b130) b27
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b165 : ¬ v 165 := u3x1 h.g12.c1784 (neg2 b249) b34
  have b160 : ¬ v 160 := u3x1 h.g12.c1783 (neg2 b249) b33
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b13 : v 13 := u3x2 h.g8.c1142 (neg2 b179) (neg2 b170)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b60 : v 60 := u12x0 (d2696 v h) (neg2 b56) b213 b209 (neg2 b95) (neg2 b55) (neg2 b32) (neg2 b26) (neg2 b22) (neg2 b135) (neg2 b29) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b11) (neg2 b13) (neg2 b48)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b228 : ¬ v 228 := u3x0 h.g11.c1583 (neg2 b135) b49
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  exact u4x4 (d2473 v h) b227 b228 b226 (neg2 b81)

theorem d3033 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 244 ∨ v 256 ∨ ¬ v 29 ∨ ¬ v 22 ∨ ¬ v 46 ∨ v 124 ∨ ¬ v 104 ∨ ¬ v 32 ∨ ¬ v 85 ∨ v 123 ∨ ¬ v 88 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b25 : ¬ v 25 := u4x0 h.g3.c373 (neg2 b26) (neg2 b46) (neg2 b47)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b122 : ¬ v 122 := u2x0 h.g5.c754 (neg2 b55)
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b120 : ¬ v 120 := u4x1 (d2461 v h) b124 b123 b122
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b24 : ¬ v 24 := u8x5 (d2355 v h) (neg2 b88) (neg2 b170) b256 (neg2 b95) (neg2 b26) (neg2 b104) b254
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b150 : ¬ v 150 := u3x1 h.g12.c1744 (neg2 b245) b24
  have b54 : ¬ v 54 := u3x1 h.g9.c1260 (neg2 b195) b24
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b35 : ¬ v 35 := u4x3 h.g2.c321 (neg2 b22) (neg2 b28) (neg2 b29)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b199 : ¬ v 199 := u3x0 h.g9.c1308 (neg2 b58) b35
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b31 : ¬ v 31 := u4x0 h.g3.c411 (neg2 b32) (neg2 b45) (neg2 b46)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  exact u3x3 h.g9.c1312 (neg2 b200) (neg2 b115) b31

theorem d3034 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 36 ∨ ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b149 : ¬ v 149 := u5x0 (d3020 v h) b80 (neg2 b36) (neg2 b144) (neg2 b73)
  have b100 : v 100 := u4x0 (d3031 v h) b149 (neg2 b144) (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b22 : v 22 := u3x2 h.g6.c907 (neg2 b144) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b26) (neg2 b36)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b162 : ¬ v 162 := u3x0 h.g7.c1019 (neg2 b73) b40
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b211 : ¬ v 211 := u2x0 h.g10.c1420 b57
  have b256 : ¬ v 256 := u11x0 (d3032 v h) (neg2 b132) (neg2 b29) (neg2 b47) (neg2 b86) (neg2 b22) (neg2 b26) (neg2 b46) (neg2 b32) b138 (neg2 b73)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b137 : ¬ v 137 := u2x0 h.g6.c848 (neg2 b58)
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b135 : ¬ v 135 := u3x1 (d2464 v h) b138 b137
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b55 : ¬ v 55 := u13x0 (d3033 v h) b244 b256 (neg2 b29) (neg2 b22) (neg2 b46) b124 (neg2 b104) (neg2 b32) (neg2 b85) b123 (neg2 b88) (neg2 b73)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b27 : v 27 := u3x2 h.g9.c1269 (neg2 b196) (neg2 b130)
  have b34 : ¬ v 34 := u4x3 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b29)
  have b169 : ¬ v 169 := u3x0 h.g7.c1064 (neg2 b86) b34
  have b200 : ¬ v 200 := u3x0 h.g9.c1314 (neg2 b130) b34
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b18 : v 18 := u3x2 h.g10.c1432 (neg2 b212) (neg2 b120)
  have b19 : v 19 := u3x2 h.g7.c1023 (neg2 b163) (neg2 b77)
  exact u5x5 (d2375 v h) (neg2 b88) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)

theorem d3035 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 196 ∨ ¬ v 169 ∨ ¬ v 36 ∨ ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b169 : v 169 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b27 : v 27 := u3x2 h.g9.c1269 (neg2 b196) (neg2 b130)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b80 : v 80 := u4x0 (d3034 v h) (neg2 b36) (neg2 b144) (neg2 b73)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b214 : ¬ v 214 := u2x0 h.g10.c1449 (neg2 b73)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b34) (neg2 b36)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b27) (neg2 b29) (neg2 b34)
  have b87 : ¬ v 87 := u3x1 h.g7.c1065 (neg2 b169) b41
  have b217 : ¬ v 217 := u3x0 h.g10.c1473 (neg2 b140) b22
  have b85 : ¬ v 85 := u3x1 h.g6.c907 (neg2 b144) b22
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b215 : ¬ v 215 := u2x0 h.g10.c1457 b57
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b216 : v 216 := u5x3 h.g10.c1442 (neg2 b78) b214 b215 b217
  have b25 : ¬ v 25 := u4x1 h.g3.c348 (neg2 b24) (neg2 b38) (neg2 b39)
  exact u3x3 h.g10.c1469 (neg2 b216) (neg2 b120) b25

theorem d3036 (v : Nat → Prop) (h : Inputs v) : v 104 ∨ ¬ v 80 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : ¬ v 104 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  exact u5x5 (d2251 v h) (neg2 b95) (neg2 b40) (neg2 b80) (neg2 b78) (neg2 b26)

theorem d3037 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 195 ∨ ¬ v 255 ∨ ¬ v 80 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b46 : v 46 := u3x2 h.g13.c1843 (neg2 b255) (neg2 b55)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b193 : ¬ v 193 := u3x1 (d2958 v h) (neg2 b99) (neg2 b73)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b192 : ¬ v 192 := u4x2 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b195)
  have b45 : ¬ v 45 := u4x2 h.g3.c432 (neg2 b38) (neg2 b39) (neg2 b46)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : ¬ v 54 := u3x1 h.g13.c1842 (neg2 b255) b45
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d3038 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 36 ∨ ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b80 : v 80 := u4x0 (d3034 v h) (neg2 b36) (neg2 b144) (neg2 b73)
  have b104 : v 104 := u3x0 (d3036 v h) (neg2 b80) (neg2 b95)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b197 : ¬ v 197 := u2x0 (d2693 v h) (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b196 : ¬ v 196 := u6x1 (d3035 v h) (neg2 b86) (neg2 b169) (neg2 b36) (neg2 b144) (neg2 b73)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b99 : ¬ v 99 := u5x0 (d3037 v h) (neg2 b195) (neg2 b255) (neg2 b80) (neg2 b73)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b22 : v 22 := u3x2 h.g6.c907 (neg2 b144) (neg2 b85)
  have b27 : v 27 := u3x2 h.g7.c1063 (neg2 b169) (neg2 b85)
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b29) (neg2 b34)

theorem d3039 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 48 ∨ ¬ v 47 ∨ ¬ v 86 ∨ ¬ v 165 ∨ ¬ v 88 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b11 : v 11 := u3x2 h.g8.c1141 (neg2 b179) (neg2 b165)
  have b9 : ¬ v 9 := u4x0 h.g1.c124 (neg2 b11) (neg2 b47) (neg2 b48)
  have b160 : ¬ v 160 := u3x1 h.g8.c1140 (neg2 b179) b9
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b33 : ¬ v 33 := u4x1 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b47)
  have b34 : ¬ v 34 := u4x1 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b48)
  have b200 : ¬ v 200 := u3x0 h.g9.c1314 (neg2 b130) b34
  have b248 : ¬ v 248 := u3x0 h.g12.c1777 (neg2 b130) b34
  have b249 : ¬ v 249 := u3x0 h.g12.c1784 (neg2 b165) b34
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g12.c1769 (neg2 b247) (neg2 b56) b33

theorem d3040 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b130 : v 130 := u2x0 (d2976 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b254 : ¬ v 254 := u2x0 h.g12.c1830 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b80 : v 80 := u4x0 (d3034 v h) (neg2 b36) (neg2 b144) (neg2 b73)
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b104 : v 104 := u3x0 (d3036 v h) (neg2 b80) (neg2 b95)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b255 : ¬ v 255 := u4x0 (d3038 v h) (neg2 b36) (neg2 b144) (neg2 b73)
  have b256 : v 256 := u4x2 (d2475 v h) (neg2 b88) b255 b254
  have b48 : v 48 := u3x2 h.g13.c1852 (neg2 b256) (neg2 b130)
  have b100 : ¬ v 100 := u7x0 (d3039 v h) (neg2 b48) (neg2 b47) (neg2 b86) (neg2 b165) (neg2 b88) (neg2 b73)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b149 : v 149 := u4x1 (d3031 v h) b100 (neg2 b144) (neg2 b73)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b90 : ¬ v 90 := u5x3 (d2297 v h) (neg2 b73) (neg2 b30) (neg2 b29) (neg2 b60)
  have b91 : ¬ v 91 := u5x0 (d2742 v h) (neg2 b24) (neg2 b78) (neg2 b38) (neg2 b80)
  exact u2x2 (d2454 v h) b90 b91

theorem d3041 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b36 : ¬ v 36 := u3x0 (d3040 v h) (neg2 b144) (neg2 b73)
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b192 : ¬ v 192 := u4x3 h.g13.c1911 (neg2 b61) (neg2 b95) (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1881 (neg2 b61) (neg2 b91) (neg2 b179)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b149 : ¬ v 149 := u4x2 (d3018 v h) (neg2 b85) (neg2 b86) (neg2 b144)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  exact u7x7 (d2554 v h) (neg2 b179) b192 b149 b188 b31 b60 (neg2 b73)

theorem d3042 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b144 : ¬ v 144 := u2x0 (d3041 v h) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b142 : ¬ v 142 := u3x0 h.g6.c895 (neg2 b73) b36
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b1 : v 1 := u3x2 h.g6.c897 (neg2 b143) (neg2 b75)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  exact u4x4 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15) (neg2 b16)

theorem d3043 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b36 : v 36 := u2x0 (d3042 v h) (neg2 b73)
  have b144 : ¬ v 144 := u2x0 (d3041 v h) (neg2 b73)
  have b152 : v 152 := u3x1 (d3012 v h) b144 (neg2 b73)
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b6 : ¬ v 6 := u4x1 h.g1.c191 (neg2 b3) (neg2 b36) (neg2 b38)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  exact u3x3 h.g4.c550 (neg2 b95) (neg2 b76) b6

theorem d3044 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected z)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b52 : ¬ v 52 := u2x0 (d2598 v h) (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b94 : ¬ v 94 := u2x0 (d2706 v h) (neg2 b73)
  have b105 : ¬ v 105 := u2x0 (d2887 v h) (neg2 b73)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b96 : ¬ v 96 := u2x0 (d2906 v h) (neg2 b73)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b144 : ¬ v 144 := u2x0 (d3041 v h) (neg2 b73)
  have b152 : v 152 := u3x1 (d3012 v h) b144 (neg2 b73)
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b36 : v 36 := u2x0 (d3042 v h) (neg2 b73)
  have b60 : v 60 := u2x0 (d3043 v h) (neg2 b73)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b45 : ¬ v 45 := u4x3 h.g3.c422 (neg2 b36) (neg2 b38) (neg2 b43)
  have b1 : ¬ v 1 := u4x0 h.g0.c86 (neg2 b5) (neg2 b36) (neg2 b38)
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d3045 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected z)
  have b73 : ¬ v 73 := u1x0 (d3044 v h) 
  exact u2x2 h.g4.c660 (neg2 b107) b73

theorem d3046 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b112 : v 112 := Classical.byContradiction (fun z => rejected z)
  have b73 : ¬ v 73 := u1x0 (d3044 v h) 
  exact u2x2 h.g5.c691 (neg2 b112) b73

theorem d3047 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 := by
  apply Classical.byContradiction
  intro rejected
  have b117 : v 117 := Classical.byContradiction (fun z => rejected z)
  have b73 : ¬ v 73 := u1x0 (d3044 v h) 
  exact u2x2 h.g5.c722 (neg2 b117) b73

theorem d3048 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected z)
  have b73 : ¬ v 73 := u1x0 (d3044 v h) 
  exact u2x2 h.g5.c753 (neg2 b122) b73

theorem d3049 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected z)
  have b73 : ¬ v 73 := u1x0 (d3044 v h) 
  exact u2x2 h.g5.c784 (neg2 b127) b73

theorem d3050 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected z)
  have b73 : ¬ v 73 := u1x0 (d3044 v h) 
  exact u2x2 h.g6.c815 (neg2 b132) b73

theorem d3051 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected z)
  have b73 : ¬ v 73 := u1x0 (d3044 v h) 
  exact u2x2 h.g6.c847 (neg2 b137) b73

theorem d3052 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 144 ∨ v 118 ∨ v 108 ∨ ¬ v 3 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b107 : ¬ v 107 := u1x0 (d3045 v h) 
  have b112 : ¬ v 112 := u1x0 (d3046 v h) 
  have b117 : ¬ v 117 := u1x0 (d3047 v h) 
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b203 : ¬ v 203 := u2x0 h.g9.c1347 (neg2 b51)
  have b202 : ¬ v 202 := u2x0 h.g9.c1333 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b204 : ¬ v 204 := u5x1 (d2508 v h) b1 (neg2 b51) b144 (neg2 b75)
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b165 : v 165 := u2x1 h.g10.c1361 (neg2 b205)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b191 : ¬ v 191 := u4x3 h.g13.c1909 (neg2 b61) (neg2 b95) (neg2 b178)
  have b187 : ¬ v 187 := u4x3 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b178)
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b115 : ¬ v 115 := u4x3 (d2460 v h) b119 b118 b117
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  exact u4x4 h.g1.c131 (neg2 b3) (neg2 b12) (neg2 b15) (neg2 b20)

theorem d3053 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 33 ∨ v 31 ∨ v 80 ∨ ¬ v 86 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b137 : ¬ v 137 := u1x0 (d3051 v h) 
  have b127 : ¬ v 127 := u1x0 (d3049 v h) 
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u3x1 (d2464 v h) b138 b137
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  exact u7x7 (d2385 v h) b33 (neg2 b247) b201 b128 (neg2 b86) b127 b198

theorem d3054 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 104 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b137 : ¬ v 137 := u1x0 (d3051 v h) 
  have b117 : ¬ v 117 := u1x0 (d3047 v h) 
  have b127 : ¬ v 127 := u1x0 (d3049 v h) 
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u3x1 (d2464 v h) b138 b137
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b33 : ¬ v 33 := u4x1 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b115 : ¬ v 115 := u4x3 (d2460 v h) b119 b118 b117
  have b125 : ¬ v 125 := u4x2 (d2462 v h) b127 b128 b129
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b150 : ¬ v 150 := u6x0 (d3053 v h) b33 b31 b80 (neg2 b86) (neg2 b51)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  exact u3x3 h.g12.c1783 (neg2 b249) (neg2 b160) b33

theorem d3055 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 249 ∨ ¬ v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b13 : v 13 := u3x2 h.g8.c1142 (neg2 b179) (neg2 b170)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  exact u4x4 h.g0.c83 (neg2 b9) (neg2 b13) (neg2 b33) (neg2 b35)

theorem d3056 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 29 ∨ ¬ v 104 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b129 : v 129 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b36) (neg2 b40)

theorem d3057 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 208 ∨ v 188 ∨ v 10 ∨ v 192 ∨ v 31 ∨ ¬ v 16 ∨ ¬ v 76 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b54 : ¬ v 54 := u3x1 h.g9.c1305 (neg2 b199) b31
  have b207 : ¬ v 207 := u3x0 h.g10.c1389 (neg2 b56) b10
  have b187 : ¬ v 187 := u3x0 h.g8.c1171 (neg2 b56) b10
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  have b4 : v 4 := u3x2 h.g10.c1400 (neg2 b209) (neg2 b145)
  exact u4x4 h.g1.c136 (neg2 b4) (neg2 b12) (neg2 b16) (neg2 b20)

theorem d3058 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 192 ∨ v 31 ∨ ¬ v 179 ∨ v 248 ∨ ¬ v 86 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b249 : ¬ v 249 := u3x1 (d3055 v h) (neg2 b201) (neg2 b179)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : ¬ v 54 := u3x1 h.g12.c1767 (neg2 b247) b31
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d3059 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 77 ∨ ¬ v 104 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b137 : ¬ v 137 := u1x0 (d3051 v h) 
  have b107 : ¬ v 107 := u1x0 (d3045 v h) 
  have b117 : ¬ v 117 := u1x0 (d3047 v h) 
  have b127 : ¬ v 127 := u1x0 (d3049 v h) 
  have b73 : ¬ v 73 := u1x0 (d3044 v h) 
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b109 : ¬ v 109 := u7x0 (d3054 v h) b80 (neg2 b3) (neg2 b6) (neg2 b104) (neg2 b51) (neg2 b36)
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u3x1 (d2464 v h) b138 b137
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b115 : ¬ v 115 := u4x3 (d2460 v h) b119 b118 b117
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b129 : ¬ v 129 := u4x0 (d3056 v h) (neg2 b29) (neg2 b104) (neg2 b36)
  have b125 : ¬ v 125 := u4x2 (d2462 v h) b127 b128 b129
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : ¬ v 201 := u7x0 (d3058 v h) b192 b31 (neg2 b179) b248 (neg2 b86) (neg2 b51)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b54 : ¬ v 54 := u3x1 h.g9.c1305 (neg2 b199) b31
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b15 : v 15 := u3x2 h.g9.c1227 (neg2 b193) (neg2 b140)
  have b213 : ¬ v 213 := u3x0 (d2963 v h) (neg2 b193) (neg2 b179)
  have b33 : v 33 := u6x1 (d3053 v h) (neg2 b150) b31 b80 (neg2 b86) (neg2 b51)
  have b19 : ¬ v 19 := u4x1 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b36)
  have b87 : v 87 := u8x0 (d2389 v h) (neg2 b77) b201 b19 b213 b128 b73 (neg2 b51)
  exact u3x3 h.g4.c640 (neg2 b104) (neg2 b87) b40

theorem d3060 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 144 ∨ ¬ v 247 ∨ ¬ v 179 ∨ v 118 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 153 ∨ ¬ v 95 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b117 : ¬ v 117 := u1x0 (d3047 v h) 
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b54 : ¬ v 54 := u3x1 h.g12.c1767 (neg2 b247) b31
  have b115 : ¬ v 115 := u4x3 (d2460 v h) b119 b118 b117
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b5 : v 5 := u3x2 h.g8.c1138 (neg2 b179) (neg2 b150)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  exact u3x3 h.g4.c554 (neg2 b95) (neg2 b81) b45

theorem d3061 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 31 ∨ v 144 ∨ ¬ v 33 ∨ ¬ v 179 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 153 ∨ ¬ v 95 ∨ ¬ v 104 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b5 : v 5 := u3x2 h.g8.c1138 (neg2 b179) (neg2 b150)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b43 : ¬ v 43 := u4x2 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g3.c412 (neg2 b31) (neg2 b33) (neg2 b45)
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  exact u4x4 (d2467 v h) b152 b154 (neg2 b150) b153

theorem d3062 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 31 ∨ ¬ v 247 ∨ ¬ v 3 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b112 : ¬ v 112 := u1x0 (d3046 v h) 
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b43 : ¬ v 43 := u4x2 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b45)
  have b30 : ¬ v 30 := u4x0 h.g3.c406 (neg2 b31) (neg2 b44) (neg2 b45)
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b53 : ¬ v 53 := u3x1 h.g12.c1766 (neg2 b247) b30
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  exact u2x2 h.g8.c1181 (neg2 b189) b145

theorem d3063 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ v 188 ∨ v 193 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : ¬ v 187 := fun z => rejected (Or.inl z)
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  exact u4x4 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b189) (neg2 b192)

theorem d3064 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 253 ∨ v 193 ∨ v 10 ∨ ¬ v 33 ∨ ¬ v 247 ∨ v 201 ∨ v 128 ∨ v 38 ∨ ¬ v 16 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : ¬ v 127 := u1x0 (d3049 v h) 
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b56 : ¬ v 56 := u3x1 h.g8.c1171 (neg2 b187) b10
  have b30 : v 30 := u3x2 h.g12.c1766 (neg2 b247) (neg2 b53)
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b19 : ¬ v 19 := u4x1 h.g2.c261 (neg2 b16) (neg2 b30) (neg2 b33)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b192 : ¬ v 192 := u3x0 h.g8.c1223 (neg2 b125) b19
  have b129 : v 129 := u4x3 (d2462 v h) b127 b128 (neg2 b125)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  exact u3x3 h.g12.c1804 (neg2 b251) (neg2 b54) b38

theorem d3065 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 40 ∨ ¬ v 87 ∨ ¬ v 33 ∨ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  exact u4x4 h.g3.c394 (neg2 b32) (neg2 b33) (neg2 b39) (neg2 b40)

theorem d3066 (v : Nat → Prop) (h : Inputs v) : v 144 ∨ ¬ v 247 ∨ v 201 ∨ ¬ v 179 ∨ v 38 ∨ ¬ v 3 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : ¬ v 144 := fun z => rejected (Or.inl z)
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u1x0 (d3049 v h) 
  have b112 : ¬ v 112 := u1x0 (d3046 v h) 
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b33 : v 33 := u7x0 (d2385 v h) (neg2 b247) b201 b128 (neg2 b86) b127 b198
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b31 : v 31 := u11x0 (d3060 v h) b144 (neg2 b247) (neg2 b179) b118 (neg2 b3) (neg2 b6) b153 (neg2 b95) (neg2 b86) (neg2 b60)
  have b10 : ¬ v 10 := u4x1 h.g1.c181 (neg2 b6) (neg2 b31) (neg2 b33)
  have b150 : ¬ v 150 := u11x0 (d3061 v h) (neg2 b31) b144 (neg2 b33) (neg2 b179) (neg2 b3) (neg2 b6) b153 (neg2 b95) (neg2 b104) (neg2 b60)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b81 : ¬ v 81 := u7x0 (d3062 v h) (neg2 b31) (neg2 b247) (neg2 b3) (neg2 b95) (neg2 b91) (neg2 b60)
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b187 : ¬ v 187 := u11x0 (d3064 v h) b253 b193 b10 (neg2 b33) (neg2 b247) b201 b128 b38 (neg2 b16) (neg2 b51)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b188 : v 188 := u6x1 (d3063 v h) b187 b193 (neg2 b95) (neg2 b91) (neg2 b51)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b125 : ¬ v 125 := u3x1 h.g8.c1178 (neg2 b188) b10
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b114 : v 114 := u4x3 (d2459 v h) b113 b112 (neg2 b110)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b87 : v 87 := u2x1 h.g5.c706 (neg2 b114)
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b19 : ¬ v 19 := u4x1 h.g2.c261 (neg2 b16) (neg2 b30) (neg2 b33)
  have b17 : ¬ v 17 := u4x1 h.g2.c259 (neg2 b16) (neg2 b30) (neg2 b31)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b211 : ¬ v 211 := u3x0 h.g10.c1426 (neg2 b56) b19
  have b212 : ¬ v 212 := u3x0 h.g10.c1431 (neg2 b115) b17
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b15 : v 15 := u3x2 h.g10.c1436 (neg2 b213) (neg2 b140)
  have b100 : ¬ v 100 := u5x0 (d3065 v h) (neg2 b40) (neg2 b87) (neg2 b33) b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  exact u4x4 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15) (neg2 b18)

theorem d3067 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b137 : ¬ v 137 := u1x0 (d3051 v h) 
  have b107 : ¬ v 107 := u1x0 (d3045 v h) 
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b38 : ¬ v 38 := u4x3 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b36)
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u3x1 (d2464 v h) b138 b137
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b109 : ¬ v 109 := u7x0 (d3054 v h) b80 (neg2 b3) (neg2 b6) (neg2 b104) (neg2 b51) (neg2 b36)
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b29 : ¬ v 29 := u8x0 (d3059 v h) b80 (neg2 b3) (neg2 b6) (neg2 b77) (neg2 b104) (neg2 b51) (neg2 b36)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b144 : v 144 := u9x0 (d3066 v h) (neg2 b247) b201 (neg2 b179) b38 (neg2 b3) (neg2 b95) (neg2 b91) (neg2 b60)
  exact u3x3 h.g6.c908 (neg2 b144) (neg2 b86) b29

theorem d3068 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 17 ∨ ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 18 ∨ v 154 ∨ v 123 ∨ ¬ v 1 ∨ ¬ v 140 ∨ ¬ v 247 ∨ ¬ v 16 ∨ ¬ v 77 ∨ ¬ v 86 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u1x0 (d3048 v h) 
  have b117 : ¬ v 117 := u1x0 (d3047 v h) 
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b32 : ¬ v 32 := u4x3 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30)
  have b31 : ¬ v 31 := u4x3 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30)
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b55 : ¬ v 55 := u3x1 h.g12.c1768 (neg2 b247) b32
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b54 : ¬ v 54 := u3x1 h.g12.c1767 (neg2 b247) b31
  have b120 : ¬ v 120 := u4x1 (d2461 v h) b124 b123 b122
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b152 : v 152 := u8x4 (d2478 v h) b17 b191 b119 (neg2 b77) b117 b154 b190
  have b22 : v 22 := u3x2 h.g9.c1272 (neg2 b197) (neg2 b140)
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  exact u4x4 h.g0.c44 (neg2 b1) (neg2 b5) (neg2 b22) (neg2 b24)

theorem d3069 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 189 ∨ ¬ v 247 ∨ v 113 ∨ ¬ v 86 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b112 : ¬ v 112 := u1x0 (d3046 v h) 
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b53 : ¬ v 53 := u3x1 h.g12.c1766 (neg2 b247) b30
  have b110 : ¬ v 110 := u4x2 (d2459 v h) b113 b112 b114
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3070 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 109 ∨ v 108 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr z))
  have b107 : ¬ v 107 := u1x0 (d3045 v h) 
  exact u4x4 (d2458 v h) b109 b108 (neg2 b105) b107

theorem d3071 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 114 ∨ v 113 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr z))
  have b112 : ¬ v 112 := u1x0 (d3046 v h) 
  exact u4x4 (d2459 v h) b113 b112 (neg2 b110) b114

theorem d3072 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 119 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr z))
  have b117 : ¬ v 117 := u1x0 (d3047 v h) 
  exact u4x4 (d2460 v h) b119 b118 b117 (neg2 b115)

theorem d3073 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ v 124 ∨ v 123 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr z))
  have b122 : ¬ v 122 := u1x0 (d3048 v h) 
  exact u4x4 (d2461 v h) b124 (neg2 b120) b123 b122

theorem d3074 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ v 129 ∨ v 128 := by
  apply Classical.byContradiction
  intro rejected
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inl z))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr z))
  have b127 : ¬ v 127 := u1x0 (d3049 v h) 
  exact u4x4 (d2462 v h) b127 b128 (neg2 b125) b129

theorem d3075 (v : Nat → Prop) (h : Inputs v) : v 134 ∨ ¬ v 130 := by
  apply Classical.byContradiction
  intro rejected
  have b134 : ¬ v 134 := fun z => rejected (Or.inl z)
  have b130 : v 130 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b132 : ¬ v 132 := u1x0 (d3050 v h) 
  exact u3x3 (d2463 v h) b134 (neg2 b130) b132

theorem d3076 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr z)
  have b137 : ¬ v 137 := u1x0 (d3051 v h) 
  exact u3x3 (d2464 v h) b138 (neg2 b135) b137

theorem d3079 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 197 ∨ ¬ v 78 ∨ v 25 ∨ v 87 ∨ v 217 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b122 : ¬ v 122 := u1x0 (d3048 v h) 
  have b132 : ¬ v 132 := u1x0 (d3050 v h) 
  exact u8x8 (d2252 v h) b87 b217 b197 b122 b132 b25 (neg2 b78) (neg2 b69)

theorem d3081 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 5 ∨ v 25 ∨ ¬ v 90 ∨ v 87 ∨ ¬ v 179 ∨ ¬ v 69 ∨ ¬ v 6 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u1x0 (d3048 v h) 
  have b132 : ¬ v 132 := u1x0 (d3050 v h) 
  exact u11x11 (d2255 v h) (neg2 b179) b87 b122 b132 (neg2 b150) (neg2 b5) (neg2 b6) b25 (neg2 b78) (neg2 b90) (neg2 b69)

theorem d3092 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 128 ∨ v 198 ∨ v 201 ∨ ¬ v 247 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u1x0 (d3049 v h) 
  exact u7x7 (d2385 v h) b33 (neg2 b247) b201 b128 (neg2 b86) b127 b198

theorem d3094 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 213 ∨ v 201 ∨ ¬ v 77 ∨ v 128 ∨ v 19 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u1x0 (d3044 v h) 
  exact u8x8 (d2389 v h) b87 (neg2 b77) b201 b19 b213 b128 b73 (neg2 b51)

theorem d3097 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 25 ∨ ¬ v 85 ∨ v 196 ∨ v 191 ∨ ¬ v 51 ∨ v 118 ∨ v 244 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b117 : ¬ v 117 := u1x0 (d3047 v h) 
  exact u9x9 (d2394 v h) b24 b191 b244 b196 b118 b117 (neg2 b51) b25 (neg2 b85)

theorem d3098 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 25 ∨ v 196 ∨ v 244 ∨ ¬ v 85 ∨ v 113 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b112 : ¬ v 112 := u1x0 (d3046 v h) 
  exact u8x8 (d2395 v h) b23 b113 b112 b196 b244 b25 (neg2 b51) (neg2 b85)

theorem d3099 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 5 ∨ v 196 ∨ v 244 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 51 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u1x0 (d3044 v h) 
  exact u9x9 (d2396 v h) b80 b73 b196 b244 (neg2 b5) b25 (neg2 b2) (neg2 b51) (neg2 b85)

theorem d3103 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 85 ∨ v 80 ∨ ¬ v 86 ∨ ¬ v 105 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b107 : ¬ v 107 := u1x0 (d3045 v h) 
  have b127 : ¬ v 127 := u1x0 (d3049 v h) 
  exact u8x8 (d2446 v h) b80 b127 b107 (neg2 b26) (neg2 b86) (neg2 b85) (neg2 b200) (neg2 b105)

theorem d3105 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ v 152 ∨ v 154 ∨ ¬ v 77 ∨ v 17 ∨ v 119 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b191 : ¬ v 191 := fun z => rejected (Or.inl z)
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b117 : ¬ v 117 := u1x0 (d3047 v h) 
  exact u8x8 (d2478 v h) b17 b191 b119 (neg2 b77) b152 b117 b154 b190

theorem d3108 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 154 ∨ v 123 ∨ ¬ v 1 ∨ ¬ v 30 ∨ ¬ v 140 ∨ ¬ v 247 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : ¬ v 32 := u4x3 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  exact u14x14 (d3068 v h) (neg2 b30) b17 (neg2 b23) (neg2 b24) (neg2 b18) b154 b123 (neg2 b1) (neg2 b140) (neg2 b247) (neg2 b16) (neg2 b77) (neg2 b86) (neg2 b51)

theorem d3109 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 142 ∨ ¬ v 30 ∨ ¬ v 140 ∨ v 201 ∨ ¬ v 247 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b142 : v 142 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b33 : v 33 := u6x0 (d3092 v h) b128 b198 b201 (neg2 b247) (neg2 b86)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b18 : ¬ v 18 := u10x0 (d3108 v h) b154 b123 (neg2 b1) (neg2 b30) (neg2 b140) (neg2 b247) (neg2 b95) (neg2 b91) (neg2 b51)
  have b99 : ¬ v 99 := u3x0 h.g4.c591 (neg2 b77) b18
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b23 : ¬ v 23 := u4x0 h.g2.c324 (neg2 b26) (neg2 b30) (neg2 b33)
  have b25 : ¬ v 25 := u4x0 h.g3.c331 (neg2 b26) (neg2 b32) (neg2 b33)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  exact u7x7 (d3098 v h) b23 b25 b196 b244 (neg2 b85) b113 (neg2 b51)

theorem d3110 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ ¬ v 30 ∨ ¬ v 140 ∨ v 201 ∨ ¬ v 247 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b142 : v 142 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b80 : v 80 := u9x0 (d3109 v h) (neg2 b142) (neg2 b30) (neg2 b140) b201 (neg2 b247) (neg2 b95) (neg2 b91) (neg2 b51)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b5 : ¬ v 5 := u4x1 h.g0.c86 (neg2 b1) (neg2 b36) (neg2 b38)
  have b31 : ¬ v 31 := u4x1 h.g3.c385 (neg2 b30) (neg2 b37) (neg2 b38)
  have b17 : ¬ v 17 := u4x1 h.g2.c280 (neg2 b16) (neg2 b37) (neg2 b38)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b54 : ¬ v 54 := u3x1 h.g12.c1767 (neg2 b247) b31
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d3111 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 201 ∨ ¬ v 247 ∨ v 3 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b30 : v 30 := u6x0 (d3069 v h) b189 (neg2 b247) b113 (neg2 b86) b186
  have b142 : ¬ v 142 := u9x0 (d3110 v h) (neg2 b30) (neg2 b140) b201 (neg2 b247) (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b36)
  have b15 : ¬ v 15 := u4x0 h.g2.c253 (neg2 b16) (neg2 b29) (neg2 b30)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b33 : v 33 := u6x0 (d3092 v h) b128 b198 b201 (neg2 b247) (neg2 b86)
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b36)
  have b19 : ¬ v 19 := u4x1 h.g2.c261 (neg2 b16) (neg2 b30) (neg2 b33)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  exact u7x7 (d3094 v h) b87 b213 b201 (neg2 b77) b128 b19 (neg2 b51)

theorem d3112 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 247 ∨ v 3 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : ¬ v 201 := fun z => rejected (Or.inl z)
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b140 : ¬ v 140 := u8x0 (d3111 v h) b201 (neg2 b247) b3 (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b33 : ¬ v 33 := u4x1 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b128 : v 128 := u6x1 (d3092 v h) b33 b198 b201 (neg2 b247) (neg2 b86)
  have b80 : v 80 := u2x1 h.g5.c792 (neg2 b128)
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  exact u4x4 h.g1.c202 (neg2 b6) (neg2 b10) (neg2 b38) (neg2 b40)

theorem d3113 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 40 ∨ ¬ v 29 ∨ ¬ v 160 ∨ ¬ v 247 ∨ ¬ v 95 ∨ ¬ v 86 ∨ ¬ v 91 ∨ v 186 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g1.c202 (neg2 b6) (neg2 b38) (neg2 b40)
  have b30 : ¬ v 30 := u4x1 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  exact u6x6 (d3069 v h) b30 b189 (neg2 b247) b113 (neg2 b86) b186

theorem d3114 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 80 ∨ v 33 ∨ ¬ v 247 ∨ ¬ v 86 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b54 : ¬ v 54 := u3x1 h.g12.c1767 (neg2 b247) b31
  have b150 : ¬ v 150 := u6x0 (d3053 v h) b33 b31 b80 (neg2 b86) (neg2 b51)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d3115 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 38 ∨ ¬ v 31 ∨ ¬ v 40 ∨ ¬ v 87 ∨ v 188 ∨ ¬ v 201 ∨ ¬ v 16 ∨ v 148 ∨ v 153 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b154 : ¬ v 154 := u3x0 h.g7.c971 (neg2 b87) b38
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b19 : v 19 := u3x2 h.g9.c1230 (neg2 b193) (neg2 b160)
  have b253 : ¬ v 253 := u3x0 h.g12.c1819 (neg2 b150) b38
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b37 : ¬ v 37 := u4x2 h.g2.c282 (neg2 b16) (neg2 b19) (neg2 b40)
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b149 : ¬ v 149 := u3x0 h.g6.c940 (neg2 b87) b37
  have b53 : ¬ v 53 := u3x1 h.g12.c1803 (neg2 b251) b37
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b30 : v 30 := u3x2 h.g9.c1318 (neg2 b201) (neg2 b145)
  have b147 : v 147 := u4x3 (d2466 v h) b148 (neg2 b145) b149
  have b2 : ¬ v 2 := u4x0 h.g0.c70 (neg2 b5) (neg2 b30) (neg2 b31)
  exact u3x3 h.g6.c921 (neg2 b147) (neg2 b51) b2

theorem d3116 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 247 ∨ v 3 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b201 : v 201 := u7x0 (d3112 v h) (neg2 b247) b3 (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b33 : ¬ v 33 := u4x1 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b80 : ¬ v 80 := u10x0 (d3113 v h) (neg2 b40) (neg2 b29) (neg2 b160) (neg2 b247) (neg2 b95) (neg2 b86) (neg2 b91) b186 (neg2 b36)
  have b31 : v 31 := u6x0 (d3114 v h) b80 b33 (neg2 b247) (neg2 b86) (neg2 b51)
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b31) (neg2 b36)
  have b193 : ¬ v 193 := u11x0 (d3115 v h) b38 (neg2 b31) (neg2 b40) (neg2 b87) b188 (neg2 b201) (neg2 b16) b148 b153 (neg2 b51)
  have b187 : v 187 := u6x0 (d3063 v h) b188 b193 (neg2 b95) (neg2 b91) (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b14 : v 14 := u3x2 h.g8.c1173 (neg2 b187) (neg2 b58)
  have b30 : v 30 := u3x2 h.g12.c1766 (neg2 b247) (neg2 b53)
  have b35 : ¬ v 35 := u4x3 h.g1.c183 (neg2 b6) (neg2 b14) (neg2 b31)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b36)
  have b170 : ¬ v 170 := u3x1 h.g9.c1322 (neg2 b201) b35
  have b251 : ¬ v 251 := u3x0 h.g12.c1803 (neg2 b53) b37
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  exact u4x4 (d2474 v h) b251 (neg2 b87) b250 b253

theorem d3117 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 256 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 140 ∨ ¬ v 160 ∨ v 143 ∨ ¬ v 77 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b33 : ¬ v 33 := u4x1 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b1 : ¬ v 1 := u4x0 h.g0.c88 (neg2 b9) (neg2 b36) (neg2 b40)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b19 : v 19 := u3x2 h.g7.c1023 (neg2 b163) (neg2 b77)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  exact u4x4 h.g2.c303 (neg2 b16) (neg2 b19) (neg2 b44) (neg2 b47)

theorem d3118 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 3 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b201 : v 201 := u7x0 (d3112 v h) (neg2 b247) b3 (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b105 : ¬ v 105 := u7x0 (d3116 v h) (neg2 b247) b3 (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b30 : v 30 := u6x0 (d3069 v h) b189 (neg2 b247) b113 (neg2 b86) b186
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b36)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b40 : ¬ v 40 := u11x0 (d3117 v h) b256 (neg2 b29) (neg2 b9) (neg2 b140) (neg2 b160) b143 (neg2 b77) (neg2 b91) (neg2 b51) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b31 : v 31 := u7x2 (d3058 v h) (neg2 b201) b192 (neg2 b179) b248 (neg2 b86) (neg2 b51)
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b4 : ¬ v 4 := u4x0 h.g1.c175 (neg2 b6) (neg2 b30) (neg2 b31)
  exact u3x3 h.g10.c1386 (neg2 b207) (neg2 b53) b4

theorem d3119 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 29 ∨ v 247 ∨ v 3 ∨ ¬ v 6 ∨ v 113 ∨ ¬ v 77 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b129 : ¬ v 129 := u4x0 (d3056 v h) (neg2 b29) (neg2 b104) (neg2 b36)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b4 : v 4 := u3x2 h.g10.c1386 (neg2 b207) (neg2 b53)
  have b12 : v 12 := u3x2 h.g8.c1172 (neg2 b187) (neg2 b57)
  have b17 : ¬ v 17 := u4x3 h.g1.c133 (neg2 b4) (neg2 b6) (neg2 b16)
  have b20 : ¬ v 20 := u4x3 h.g1.c136 (neg2 b4) (neg2 b12) (neg2 b16)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b191 : ¬ v 191 := u3x0 h.g8.c1217 (neg2 b57) b20
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b15 : v 15 := u3x2 h.g9.c1227 (neg2 b193) (neg2 b140)
  have b37 : ¬ v 37 := u4x3 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  exact u3x3 (d3055 v h) (neg2 b201) (neg2 b249) (neg2 b179)

theorem d3120 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 29 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : ¬ v 3 := u5x0 (d3067 v h) (neg2 b95) (neg2 b91) (neg2 b60) (neg2 b36)
  have b247 : ¬ v 247 := u6x0 (d3118 v h) b3 (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b87 : v 87 := u10x0 (d3119 v h) (neg2 b29) b247 b3 (neg2 b6) b113 (neg2 b77) (neg2 b91) (neg2 b51) (neg2 b36)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b33 : ¬ v 33 := u4x1 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b4 : ¬ v 4 := u4x0 h.g1.c137 (neg2 b14) (neg2 b16) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g1.c202 (neg2 b6) (neg2 b38) (neg2 b40)
  have b30 : ¬ v 30 := u4x1 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b19 : ¬ v 19 := u4x1 h.g2.c282 (neg2 b16) (neg2 b37) (neg2 b40)
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b110 : ¬ v 110 := u3x1 h.g12.c1773 (neg2 b248) b30
  have b193 : ¬ v 193 := u3x0 h.g9.c1230 (neg2 b160) b19
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b187 : v 187 := u6x0 (d3063 v h) b188 b193 (neg2 b95) (neg2 b91) (neg2 b51)
  have b74 : v 74 := u2x1 h.g7.c1012 (neg2 b162)
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b1 : ¬ v 1 := u4x0 h.g0.c88 (neg2 b9) (neg2 b36) (neg2 b40)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b47 : ¬ v 47 := u4x3 h.g3.c424 (neg2 b36) (neg2 b40) (neg2 b43)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b105 : ¬ v 105 := u3x1 h.g10.c1392 (neg2 b208) b3
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d3121 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 208 ∨ v 188 ∨ ¬ v 178 ∨ v 201 ∨ ¬ v 40 ∨ v 129 ∨ ¬ v 29 ∨ ¬ v 16 ∨ ¬ v 95 ∨ ¬ v 76 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b13) (neg2 b6) (neg2 b14)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b115 : ¬ v 115 := u3x1 h.g8.c1131 (neg2 b178) b5
  have b31 : ¬ v 31 := u4x1 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b10 : ¬ v 10 := u4x1 h.g1.c202 (neg2 b6) (neg2 b38) (neg2 b40)
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b199 : ¬ v 199 := u9x0 (d3057 v h) b208 b188 b10 b192 b31 (neg2 b16) (neg2 b76) (neg2 b51)
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u2x2 h.g9.c1309 (neg2 b200) b125

theorem d3122 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 208 ∨ v 188 ∨ ¬ v 105 ∨ v 201 ∨ ¬ v 40 ∨ ¬ v 29 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b129 : ¬ v 129 := u4x0 (d3056 v h) (neg2 b29) (neg2 b104) (neg2 b36)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b31 : ¬ v 31 := u4x1 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b10 : ¬ v 10 := u4x1 h.g1.c202 (neg2 b6) (neg2 b38) (neg2 b40)
  have b15 : ¬ v 15 := u4x0 h.g2.c274 (neg2 b16) (neg2 b36) (neg2 b37)
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b199 : ¬ v 199 := u9x0 (d3057 v h) b208 b188 b10 b192 b31 (neg2 b16) (neg2 b76) (neg2 b51)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3123 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 199 ∨ v 118 ∨ v 208 ∨ v 188 ∨ ¬ v 40 ∨ ¬ v 29 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : ¬ v 31 := u4x1 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b10 : ¬ v 10 := u4x1 h.g1.c202 (neg2 b6) (neg2 b38) (neg2 b40)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b192 : v 192 := u9x4 (d3057 v h) (neg2 b199) b208 b188 b10 b31 (neg2 b16) (neg2 b76) (neg2 b51)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  exact u2x2 h.g8.c1219 (neg2 b192) b115

theorem d3124 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 56 ∨ ¬ v 170 ∨ v 208 ∨ v 188 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b207 : ¬ v 207 := u3x0 h.g10.c1389 (neg2 b56) b10
  have b187 : ¬ v 187 := u3x0 h.g8.c1171 (neg2 b56) b10
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u6x2 (d3063 v h) b187 b188 (neg2 b95) (neg2 b91) (neg2 b51)
  have b14 : v 14 := u3x2 h.g10.c1404 (neg2 b209) (neg2 b170)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b21 : v 21 := u3x2 h.g9.c1232 (neg2 b193) (neg2 b170)
  have b4 : v 4 := u3x2 h.g10.c1400 (neg2 b209) (neg2 b145)
  exact u4x4 h.g1.c137 (neg2 b4) (neg2 b14) (neg2 b16) (neg2 b21)

theorem d3125 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ v 38 ∨ ¬ v 199 ∨ ¬ v 249 ∨ v 188 ∨ ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : ¬ v 187 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u6x2 (d3063 v h) b187 b188 (neg2 b95) (neg2 b91) (neg2 b51)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b21 : v 21 := u3x2 h.g9.c1232 (neg2 b193) (neg2 b170)
  have b30 : v 30 := u3x2 h.g12.c1780 (neg2 b249) (neg2 b145)
  have b253 : ¬ v 253 := u3x0 h.g12.c1819 (neg2 b150) b38
  have b35 : ¬ v 35 := u4x3 h.g2.c263 (neg2 b16) (neg2 b21) (neg2 b30)
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b58 : ¬ v 58 := u3x1 h.g9.c1308 (neg2 b199) b35
  exact u2x2 h.g12.c1800 (neg2 b251) b58

theorem d3126 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 201 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b247 : ¬ v 247 := u6x0 (d3118 v h) b3 (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b87 : v 87 := u10x0 (d3119 v h) (neg2 b29) b247 b3 (neg2 b6) b113 (neg2 b77) (neg2 b91) (neg2 b51) (neg2 b36)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b129 : ¬ v 129 := u4x0 (d3056 v h) (neg2 b29) (neg2 b104) (neg2 b36)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b135 : ¬ v 135 := u13x0 (d3121 v h) b208 b188 (neg2 b178) b201 (neg2 b40) b129 (neg2 b29) (neg2 b16) (neg2 b95) (neg2 b76) (neg2 b51) (neg2 b36)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b80 : ¬ v 80 := u11x0 (d3122 v h) b208 b188 (neg2 b105) b201 (neg2 b40) (neg2 b29) (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b38 : ¬ v 38 := u11x0 (d3123 v h) (neg2 b199) b118 b208 b188 (neg2 b40) (neg2 b29) (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b10 : v 10 := u8x0 (d3124 v h) (neg2 b56) (neg2 b170) b208 b188 (neg2 b95) (neg2 b91) (neg2 b51)
  have b187 : v 187 := u9x0 (d3125 v h) b38 (neg2 b199) (neg2 b249) b188 (neg2 b87) (neg2 b95) (neg2 b91) (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b30 : v 30 := u3x2 h.g9.c1304 (neg2 b199) (neg2 b53)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b36)
  have b15 : ¬ v 15 := u4x0 h.g2.c253 (neg2 b16) (neg2 b29) (neg2 b30)
  have b251 : ¬ v 251 := u3x0 h.g12.c1803 (neg2 b53) b37
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b150 : ¬ v 150 := u3x1 h.g12.c1819 (neg2 b253) b38
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b19 : v 19 := u8x1 (d2753 v h) (neg2 b199) (neg2 b53) (neg2 b16) b193 (neg2 b29) (neg2 b105) b190
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b4 : ¬ v 4 := u4x0 h.g1.c135 (neg2 b10) (neg2 b16) (neg2 b19)
  have b17 : ¬ v 17 := u4x2 h.g1.c139 (neg2 b6) (neg2 b10) (neg2 b19)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b21 : v 21 := u3x2 h.g10.c1441 (neg2 b213) (neg2 b170)
  have b14 : v 14 := u3x2 h.g10.c1404 (neg2 b209) (neg2 b170)
  exact u4x4 h.g1.c146 (neg2 b10) (neg2 b14) (neg2 b19) (neg2 b21)

theorem d3128 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 12 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : v 30 := u3x2 h.g9.c1304 (neg2 b199) (neg2 b53)
  have b34 : v 34 := u3x2 h.g9.c1307 (neg2 b199) (neg2 b57)
  exact u4x4 h.g1.c178 (neg2 b4) (neg2 b12) (neg2 b30) (neg2 b34)

theorem d3129 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 40 ∨ ¬ v 95 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b128 : v 128 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b80 : v 80 := u2x1 h.g5.c792 (neg2 b128)
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  exact u4x4 h.g1.c202 (neg2 b6) (neg2 b10) (neg2 b38) (neg2 b40)

theorem d3130 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 187 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b4 : v 4 := u3x2 h.g10.c1386 (neg2 b207) (neg2 b53)
  have b12 : v 12 := u3x2 h.g8.c1172 (neg2 b187) (neg2 b57)
  exact u5x5 (d3128 v h) (neg2 b199) (neg2 b12) (neg2 b4) (neg2 b57) (neg2 b53)

theorem d3131 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 109 ∨ ¬ v 86 ∨ v 102 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  exact u5x5 (d2803 v h) (neg2 b109) (neg2 b100) (neg2 b86) (neg2 b32) (neg2 b36)

theorem d3132 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 19 ∨ ¬ v 10 ∨ ¬ v 77 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d3133 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 87 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36) (neg2 b39)

theorem d3134 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 199 ∨ v 189 ∨ v 113 ∨ ¬ v 86 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b53 : ¬ v 53 := u3x1 h.g9.c1304 (neg2 b199) b30
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3135 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b3 : ¬ v 3 := u5x0 (d3067 v h) (neg2 b95) (neg2 b91) (neg2 b60) (neg2 b36)
  have b247 : ¬ v 247 := u6x0 (d3118 v h) b3 (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b129 : ¬ v 129 := u4x0 (d3056 v h) (neg2 b29) (neg2 b104) (neg2 b36)
  have b87 : v 87 := u10x0 (d3119 v h) (neg2 b29) b247 b3 (neg2 b6) b113 (neg2 b77) (neg2 b91) (neg2 b51) (neg2 b36)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b160 : ¬ v 160 := u6x0 (d3120 v h) (neg2 b29) (neg2 b95) (neg2 b91) (neg2 b60) (neg2 b36)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b178 : ¬ v 178 := u8x0 (d3126 v h) b201 (neg2 b29) b3 (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b128 : ¬ v 128 := u4x0 (d3129 v h) (neg2 b40) (neg2 b95) (neg2 b76)
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b100 : ¬ v 100 := u5x0 (d3133 v h) (neg2 b87) (neg2 b29) b102 (neg2 b36)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b123 : ¬ v 123 := u3x0 h.g5.c765 (neg2 b78) b25
  have b30 : v 30 := u6x0 (d3134 v h) (neg2 b199) b189 b113 (neg2 b86) b186
  have b32 : ¬ v 32 := u4x3 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30)
  have b22 : ¬ v 22 := u4x0 h.g2.c316 (neg2 b23) (neg2 b29) (neg2 b30)
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b55 : ¬ v 55 := u3x1 h.g9.c1306 (neg2 b199) b32
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d3136 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 95 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  exact u5x5 (d2742 v h) (neg2 b91) (neg2 b24) (neg2 b78) (neg2 b38) (neg2 b80)

theorem d3137 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b3 : ¬ v 3 := u5x0 (d3067 v h) (neg2 b95) (neg2 b91) (neg2 b60) (neg2 b36)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b247 : ¬ v 247 := u6x0 (d3118 v h) b3 (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b36)
  have b29 : ¬ v 29 := u5x0 (d3135 v h) (neg2 b95) (neg2 b91) (neg2 b60) (neg2 b36)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b17 : ¬ v 17 := u4x2 h.g1.c141 (neg2 b6) (neg2 b14) (neg2 b21)
  have b15 : ¬ v 15 := u4x0 h.g2.c274 (neg2 b16) (neg2 b36) (neg2 b37)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b78 : ¬ v 78 := u4x0 (d3136 v h) (neg2 b80) (neg2 b95) (neg2 b91)
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b119 : ¬ v 119 := u5x0 (d2388 v h) (neg2 b85) (neg2 b38) (neg2 b26) (neg2 b104)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b130 : v 130 := u2x1 h.g10.c1428 (neg2 b212)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b34 : v 34 := u3x2 h.g12.c1777 (neg2 b248) (neg2 b130)
  have b87 : v 87 := u2x1 h.g6.c831 (neg2 b134)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b33 : ¬ v 33 := u4x2 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b34)
  have b30 : ¬ v 30 := u4x0 h.g3.c386 (neg2 b32) (neg2 b37) (neg2 b39)
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3138 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 30 ∨ v 29 ∨ v 208 ∨ v 33 ∨ ¬ v 24 ∨ v 109 ∨ ¬ v 100 ∨ ¬ v 31 ∨ ¬ v 104 ∨ ¬ v 76 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b199 : ¬ v 199 := u7x0 (d2792 v h) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b110 : ¬ v 110 := u3x1 h.g9.c1311 (neg2 b200) b30
  have b248 : ¬ v 248 := u3x0 h.g12.c1776 (neg2 b125) b33
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : ¬ v 53 := u3x1 h.g12.c1766 (neg2 b247) b30
  exact u2x2 h.g8.c1166 (neg2 b187) b53

theorem d3139 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 14 ∨ v 192 ∨ v 29 ∨ ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 76 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b105 : ¬ v 105 := u3x1 h.g9.c1310 (neg2 b200) b29
  have b193 : ¬ v 193 := u4x2 h.g13.c2130 (neg2 b96) (neg2 b104) (neg2 b200)
  have b248 : ¬ v 248 := u3x0 h.g12.c1776 (neg2 b125) b33
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b21 : ¬ v 21 := u4x3 h.g1.c146 (neg2 b10) (neg2 b14) (neg2 b19)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b58 : ¬ v 58 := u3x1 h.g8.c1218 (neg2 b191) b21
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d3140 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 113 ∨ v 30 ∨ v 29 ∨ v 33 ∨ ¬ v 86 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b145 : ¬ v 145 := u3x1 h.g9.c1318 (neg2 b201) b30
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b247 : ¬ v 247 := u6x2 (d3069 v h) b30 b189 b113 (neg2 b86) b186
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  exact u3x3 h.g12.c1772 (neg2 b248) (neg2 b105) b29

theorem d3141 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 4 ∨ v 30 ∨ v 208 ∨ ¬ v 24 ∨ ¬ v 100 ∨ ¬ v 31 ∨ ¬ v 104 ∨ ¬ v 76 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b189 : v 189 := u6x2 (d3134 v h) b30 (neg2 b199) b113 (neg2 b86) b186
  have b57 : ¬ v 57 := u7x1 (d2792 v h) (neg2 b199) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b209 : ¬ v 209 := u3x0 h.g10.c1400 (neg2 b145) b4
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d3142 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 37 ∨ ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 76 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b109 : ¬ v 109 := u5x1 (d3131 v h) (neg2 b100) (neg2 b86) b102 (neg2 b36)
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b29 : ¬ v 29 := u4x0 h.g3.c380 (neg2 b31) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x0 h.g3.c385 (neg2 b31) (neg2 b37) (neg2 b38)
  have b3 : v 3 := u12x0 (d3138 v h) b30 b29 b208 b33 (neg2 b24) b109 (neg2 b100) (neg2 b31) (neg2 b104) (neg2 b76) (neg2 b51)
  have b6 : ¬ v 6 := u4x1 h.g1.c191 (neg2 b3) (neg2 b36) (neg2 b38)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b201 : ¬ v 201 := u7x0 (d3140 v h) b113 b30 b29 b33 (neg2 b86) (neg2 b51)
  have b199 : ¬ v 199 := u10x0 (d3141 v h) b4 b30 b208 (neg2 b24) (neg2 b100) (neg2 b31) (neg2 b104) (neg2 b76) (neg2 b51)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b105 : ¬ v 105 := u3x1 h.g9.c1310 (neg2 b200) b29
  have b193 : ¬ v 193 := u4x2 h.g13.c2130 (neg2 b96) (neg2 b104) (neg2 b200)
  have b14 : ¬ v 14 := u8x1 (d3139 v h) (neg2 b200) b192 b29 (neg2 b96) (neg2 b104) (neg2 b76) (neg2 b51)
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b138 : ¬ v 138 := u3x0 h.g6.c857 (neg2 b76) b14
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b15 : ¬ v 15 := u4x2 h.g1.c130 (neg2 b3) (neg2 b10) (neg2 b19)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b241 : ¬ v 241 := u3x0 h.g11.c1705 (neg2 b140) b15
  exact u5x5 h.g11.c1674 (neg2 b84) b238 b239 b240 b241

theorem d3143 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 148 ∨ ¬ v 11 ∨ ¬ v 209 ∨ v 149 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  have b147 : v 147 := u4x3 (d2466 v h) b148 (neg2 b145) b149
  have b4 : v 4 := u3x2 h.g10.c1400 (neg2 b209) (neg2 b145)
  have b2 : ¬ v 2 := u4x0 h.g0.c10 (neg2 b11) (neg2 b4) (neg2 b12)
  exact u3x3 h.g6.c921 (neg2 b147) (neg2 b51) b2

theorem d3144 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 114 ∨ ¬ v 37 ∨ v 228 ∨ v 208 ∨ ¬ v 18 ∨ v 169 ∨ v 149 ∨ ¬ v 100 ∨ ¬ v 19 ∨ ¬ v 104 ∨ ¬ v 76 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b8 : ¬ v 8 := u4x0 h.g1.c142 (neg2 b10) (neg2 b18) (neg2 b19)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b187 : ¬ v 187 := u3x0 h.g8.c1170 (neg2 b55) b8
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b11 : v 11 := u3x2 h.g7.c1045 (neg2 b167) (neg2 b51)
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b81 : ¬ v 81 := u4x3 (d2473 v h) b227 b228 b226
  have b148 : ¬ v 148 := u2x0 h.g6.c927 b81
  have b189 : ¬ v 189 := u6x0 (d3143 v h) b148 (neg2 b11) (neg2 b209) b149 (neg2 b51)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b105 : ¬ v 105 := u5x4 (d2813 v h) (neg2 b200) (neg2 b110) (neg2 b37) (neg2 b36)
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b4 : v 4 := u3x2 h.g5.c701 (neg2 b113) (neg2 b76)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b3 : ¬ v 3 := u4x0 h.g1.c190 (neg2 b4) (neg2 b36) (neg2 b37)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  exact u3x3 h.g10.c1399 (neg2 b209) (neg2 b140) b3

theorem d3145 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 201 ∨ v 38 ∨ ¬ v 80 ∨ v 119 ∨ ¬ v 18 ∨ v 109 ∨ ¬ v 32 ∨ v 124 ∨ v 144 ∨ ¬ v 19 ∨ ¬ v 31 ∨ ¬ v 76 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b155 : ¬ v 155 := u5x4 (d2607 v h) (neg2 b179) (neg2 b18) (neg2 b19) (neg2 b160)
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b9) (neg2 b36)
  have b225 : ¬ v 225 := u3x0 h.g11.c1552 (neg2 b160) b40
  have b223 : v 223 := u4x0 (d2472 v h) b225 (neg2 b80) b222
  have b54 : ¬ v 54 := u3x1 h.g11.c1535 (neg2 b223) b38
  have b55 : ¬ v 55 := u3x1 h.g11.c1536 (neg2 b223) b39
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b123 : v 123 := u3x2 (d3073 v h) (neg2 b120) b124
  have b6 : v 6 := u3x2 h.g5.c732 (neg2 b118) (neg2 b76)
  have b8 : v 8 := u3x2 h.g5.c763 (neg2 b123) (neg2 b76)
  exact u4x4 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d3146 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 188 ∨ ¬ v 3 ∨ ¬ v 201 ∨ ¬ v 37 ∨ v 119 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 76 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b30 : ¬ v 30 := u4x1 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b145 : ¬ v 145 := u3x1 h.g9.c1318 (neg2 b201) b30
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : ¬ v 54 := u3x1 h.g8.c1169 (neg2 b187) b6
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d3147 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 105 ∨ v 188 ∨ v 113 ∨ ¬ v 201 ∨ ¬ v 37 ∨ ¬ v 26 ∨ ¬ v 19 ∨ ¬ v 96 ∨ ¬ v 86 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b22 : ¬ v 22 := u5x2 (d2692 v h) (neg2 b96) (neg2 b29) (neg2 b86) (neg2 b85)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b30 : ¬ v 30 := u4x1 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b240 : ¬ v 240 := u3x0 h.g11.c1698 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b145 : ¬ v 145 := u3x1 h.g9.c1318 (neg2 b201) b30
  have b23 : v 23 := u7x0 (d3098 v h) b25 b196 b244 (neg2 b85) b113 (neg2 b51)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b16 : ¬ v 16 := u4x0 h.g2.c240 (neg2 b19) (neg2 b23) (neg2 b26)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b191 : ¬ v 191 := u3x0 h.g8.c1214 (neg2 b53) b16
  have b239 : ¬ v 239 := u3x0 h.g11.c1692 (neg2 b53) b16
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  exact u3x3 h.g11.c1707 (neg2 b241) (neg2 b150) b17

theorem d3148 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 158 ∨ v 153 ∨ v 159 ∨ ¬ v 31 ∨ ¬ v 96 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b154 : ¬ v 154 := u2x1 (d2871 v h) (neg2 b96)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b195 : ¬ v 195 := u4x3 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b193)
  have b196 : ¬ v 196 := u4x3 h.g13.c2100 (neg2 b96) (neg2 b100) (neg2 b193)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b157 : v 157 := u4x3 (d2468 v h) b158 (neg2 b155) b159
  exact u3x3 h.g7.c983 (neg2 b157) (neg2 b51) b7

theorem d3149 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 178 ∨ ¬ v 160 ∨ ¬ v 80 ∨ ¬ v 24 ∨ ¬ v 26 ∨ v 164 ∨ ¬ v 19 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b5 : v 5 := u3x2 h.g8.c1131 (neg2 b178) (neg2 b115)
  have b40 : ¬ v 40 := u4x3 h.g2.c277 (neg2 b15) (neg2 b19) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c55 (neg2 b5) (neg2 b24) (neg2 b26)
  have b163 : ¬ v 163 := u3x0 h.g7.c1026 (neg2 b80) b40
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  exact u4x4 (d2469 v h) (neg2 b160) b162 b163 b164

theorem d3150 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 38 ∨ ¬ v 37 ∨ ¬ v 80 ∨ ¬ v 26 ∨ v 164 ∨ v 159 ∨ v 144 ∨ ¬ v 19 ∨ ¬ v 96 ∨ ¬ v 86 ∨ ¬ v 76 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g4.c560 (neg2 b96) b38
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b153 : ¬ v 153 := u3x0 h.g7.c964 (neg2 b80) b38
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b109 : ¬ v 109 := u5x1 (d3131 v h) (neg2 b100) (neg2 b86) b102 (neg2 b36)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b3 : v 3 := u15x0 (d3145 v h) (neg2 b201) b38 (neg2 b80) b119 (neg2 b18) b109 (neg2 b32) b124 b144 (neg2 b19) (neg2 b31) (neg2 b76) (neg2 b51) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b140 : ¬ v 140 := u12x0 (d3146 v h) b188 (neg2 b3) (neg2 b201) (neg2 b37) b119 (neg2 b18) (neg2 b32) (neg2 b31) (neg2 b76) (neg2 b51) (neg2 b36)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b29 : ¬ v 29 := u12x0 (d3147 v h) (neg2 b105) b188 b113 (neg2 b201) (neg2 b37) (neg2 b26) (neg2 b19) (neg2 b96) (neg2 b86) (neg2 b51) (neg2 b36)
  have b30 : v 30 := u7x2 (d3140 v h) (neg2 b201) b113 b29 b33 (neg2 b86) (neg2 b51)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b39 : ¬ v 39 := u4x3 h.g3.c386 (neg2 b30) (neg2 b32) (neg2 b37)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b158 : ¬ v 158 := u3x0 h.g7.c995 (neg2 b80) b39
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b193 : ¬ v 193 := u7x0 (d3148 v h) b158 b153 b159 (neg2 b31) (neg2 b96) (neg2 b51)
  have b192 : ¬ v 192 := u10x0 (d3149 v h) (neg2 b178) (neg2 b160) (neg2 b80) (neg2 b24) (neg2 b26) b164 (neg2 b19) (neg2 b51) (neg2 b36)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b240 : v 240 := u9x7 (d2601 v h) (neg2 b191) (neg2 b58) b17 (neg2 b18) (neg2 b84) (neg2 b201) (neg2 b32) b238
  have b21 : v 21 := u3x2 h.g8.c1218 (neg2 b191) (neg2 b58)
  have b135 : v 135 := u2x1 h.g11.c1697 (neg2 b240)
  have b15 : v 15 := u3x2 h.g11.c1698 (neg2 b240) (neg2 b105)
  have b14 : ¬ v 14 := u4x1 h.g1.c132 (neg2 b3) (neg2 b15) (neg2 b21)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  exact u3x3 h.g6.c857 (neg2 b138) (neg2 b76) b14

theorem d3151 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 96 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b38 : ¬ v 38 := u7x0 (d3142 v h) (neg2 b37) (neg2 b96) (neg2 b104) (neg2 b76) (neg2 b51) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g4.c560 (neg2 b96) b38
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b200 : ¬ v 200 := u14x0 (d3144 v h) b114 (neg2 b37) b228 b208 (neg2 b18) b169 b149 (neg2 b100) (neg2 b19) (neg2 b104) (neg2 b76) (neg2 b51) (neg2 b36)
  have b201 : ¬ v 201 := u14x0 (d3150 v h) b38 (neg2 b37) (neg2 b80) (neg2 b26) b164 b159 b144 (neg2 b19) (neg2 b96) (neg2 b86) (neg2 b76) (neg2 b51) (neg2 b36)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b53 : ¬ v 53 := u7x1 (d2797 v h) (neg2 b199) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b57 : ¬ v 57 := u7x1 (d2792 v h) (neg2 b199) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b227 : ¬ v 227 := u2x0 h.g11.c1569 b57
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b81 : ¬ v 81 := u4x3 (d2473 v h) b227 b228 b226
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b148 : ¬ v 148 := u2x0 h.g6.c927 b81
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b11 : v 11 := u3x2 h.g7.c1045 (neg2 b167) (neg2 b51)
  have b189 : ¬ v 189 := u6x0 (d3143 v h) b148 (neg2 b11) (neg2 b209) b149 (neg2 b51)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b4 : v 4 := u3x2 h.g5.c701 (neg2 b113) (neg2 b76)
  have b3 : ¬ v 3 := u4x0 h.g1.c190 (neg2 b4) (neg2 b36) (neg2 b37)
  have b140 : ¬ v 140 := u3x1 h.g10.c1399 (neg2 b209) b3
  have b105 : ¬ v 105 := u3x1 h.g8.c1175 (neg2 b188) b3
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d3152 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b95 : ¬ v 95 := u4x0 (d3137 v h) (neg2 b91) (neg2 b60) (neg2 b36)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b109 : ¬ v 109 := u5x1 (d3131 v h) (neg2 b100) (neg2 b86) b102 (neg2 b36)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b80 : ¬ v 80 := u5x0 (d3151 v h) (neg2 b96) (neg2 b91) (neg2 b51) (neg2 b36)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b22 : v 22 := u7x3 (d2486 v h) (neg2 b140) b244 b196 b25 (neg2 b85) (neg2 b51)
  have b29 : ¬ v 29 := u5x1 (d2692 v h) (neg2 b96) (neg2 b22) (neg2 b86) (neg2 b85)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d3153 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b109 : ¬ v 109 := u5x0 (d2803 v h) (neg2 b100) (neg2 b86) (neg2 b32) (neg2 b36)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b143 : v 143 := u7x1 (d2270 v h) (neg2 b90) b108 b109 b144 (neg2 b60) b176
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b23 : v 23 := u7x0 (d3098 v h) b25 b196 b244 (neg2 b85) b113 (neg2 b51)
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b9 : ¬ v 9 := u4x1 h.g0.c51 (neg2 b2) (neg2 b23) (neg2 b26)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b160 : ¬ v 160 := u3x1 h.g8.c1140 (neg2 b179) b9
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : ¬ v 199 := u7x0 (d2792 v h) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3154 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 25 ∨ ¬ v 18 ∨ ¬ v 145 ∨ ¬ v 140 ∨ ¬ v 86 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b23 : v 23 := u7x0 (d3098 v h) b25 b196 b244 (neg2 b85) b113 (neg2 b51)
  have b22 : v 22 := u7x3 (d2486 v h) (neg2 b140) b244 b196 b25 (neg2 b85) (neg2 b51)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b29 : v 29 := u3x2 h.g12.c1779 (neg2 b249) (neg2 b140)
  have b30 : v 30 := u3x2 h.g12.c1780 (neg2 b249) (neg2 b145)
  exact u4x4 h.g2.c316 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d3156 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 78 ∨ ¬ v 26 ∨ ¬ v 140 ∨ ¬ v 104 ∨ ¬ v 19 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b26) (neg2 b36)
  have b15 : ¬ v 15 := u4x0 h.g2.c235 (neg2 b19) (neg2 b22) (neg2 b26)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b70 : ¬ v 70 := u3x1 h.g3.c463 (neg2 b60) b15
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b94 : ¬ v 94 := u2x0 h.g4.c540 b70
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  exact u3x3 h.g10.c1424 (neg2 b211) (neg2 b54) b17

theorem d3157 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 179 ∨ ¬ v 104 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b100 : ¬ v 100 := u10x0 (d3154 v h) b25 (neg2 b18) (neg2 b145) (neg2 b140) (neg2 b86) (neg2 b19) b201 b80 (neg2 b51)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b22 : ¬ v 22 := u9x0 (d3156 v h) (neg2 b78) (neg2 b26) (neg2 b140) (neg2 b104) (neg2 b19) b80 (neg2 b60) (neg2 b36)
  have b29 : v 29 := u5x1 (d2651 v h) b22 (neg2 b90) (neg2 b86) (neg2 b78)
  have b143 : ¬ v 143 := u3x0 h.g6.c900 (neg2 b78) b22
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b217 : ¬ v 217 := u3x0 h.g10.c1473 (neg2 b140) b22
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b87 : v 87 := u6x4 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b217
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b33 : ¬ v 33 := u4x1 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b46 : ¬ v 46 := u4x2 h.g2.c310 (neg2 b18) (neg2 b19) (neg2 b47)
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b81 : ¬ v 81 := u3x1 h.g4.c594 (neg2 b99) b46
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  exact u3x3 (d2471 v h) (neg2 b170) b173 b172

theorem d3158 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 22 ∨ v 18 ∨ ¬ v 179 ∨ ¬ v 86 ∨ ¬ v 19 ∨ v 96 ∨ v 80 ∨ ¬ v 90 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b77 : ¬ v 77 := u3x1 h.g4.c591 (neg2 b99) b18
  have b29 : v 29 := u5x1 (d2651 v h) b22 (neg2 b90) (neg2 b86) (neg2 b78)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b6 : v 6 := u3x2 h.g4.c543 (neg2 b94) (neg2 b69)
  have b192 : ¬ v 192 := u4x3 h.g13.c1903 (neg2 b60) (neg2 b94) (neg2 b179)
  have b191 : ¬ v 191 := u4x3 h.g13.c1902 (neg2 b60) (neg2 b94) (neg2 b179)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b33 : ¬ v 33 := u4x3 h.g2.c256 (neg2 b15) (neg2 b19) (neg2 b29)
  have b150 : ¬ v 150 := u6x0 (d3053 v h) b33 b31 b80 (neg2 b86) (neg2 b51)
  exact u2x2 h.g8.c1226 (neg2 b193) b150

theorem d3159 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 18 ∨ ¬ v 26 ∨ ¬ v 179 ∨ ¬ v 86 ∨ ¬ v 19 ∨ v 201 ∨ v 96 ∨ v 80 ∨ ¬ v 90 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b245 : ¬ v 245 := u3x0 h.g12.c1742 (neg2 b140) b22
  have b99 : ¬ v 99 := u10x0 (d3158 v h) b22 b18 (neg2 b179) (neg2 b86) (neg2 b19) b96 b80 (neg2 b90) (neg2 b60)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b25 : v 25 := u7x4 (d2486 v h) (neg2 b140) b244 b196 b22 (neg2 b85) (neg2 b51)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b33 : ¬ v 33 := u4x3 h.g3.c331 (neg2 b25) (neg2 b26) (neg2 b32)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b35 : ¬ v 35 := u4x3 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32)
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b199 : ¬ v 199 := u3x0 h.g9.c1308 (neg2 b58) b35
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3160 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 179 ∨ ¬ v 104 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b18 : ¬ v 18 := u9x0 (d3157 v h) (neg2 b26) (neg2 b179) (neg2 b104) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b22 : v 22 := u11x0 (d3159 v h) b18 (neg2 b26) (neg2 b179) (neg2 b86) (neg2 b19) b201 b96 b80 (neg2 b90) (neg2 b60)
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b26) (neg2 b36)
  have b15 : ¬ v 15 := u4x0 h.g2.c235 (neg2 b19) (neg2 b22) (neg2 b26)
  have b78 : ¬ v 78 := u9x1 (d3156 v h) (neg2 b22) (neg2 b26) (neg2 b140) (neg2 b104) (neg2 b19) b80 (neg2 b60) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b55 : ¬ v 55 := u3x1 h.g8.c1215 (neg2 b191) b18
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d3161 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 22 ∨ ¬ v 78 ∨ ¬ v 179 ∨ ¬ v 86 ∨ ¬ v 90 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b6 : v 6 := u3x2 h.g4.c543 (neg2 b94) (neg2 b69)
  have b192 : ¬ v 192 := u4x3 h.g13.c1903 (neg2 b60) (neg2 b94) (neg2 b179)
  have b191 : ¬ v 191 := u4x3 h.g13.c1902 (neg2 b60) (neg2 b94) (neg2 b179)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b17 : ¬ v 17 := u4x3 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b22)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b23 : ¬ v 23 := u4x3 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22)
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b153 : ¬ v 153 := u3x0 h.g6.c962 (neg2 b78) b24
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b148 : ¬ v 148 := u3x0 h.g6.c931 (neg2 b78) b23
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b31 : v 31 := u3x2 h.g7.c970 (neg2 b154) (neg2 b86)
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  exact u4x4 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b30) (neg2 b31)

theorem d3162 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 24 ∨ ¬ v 77 ∨ ¬ v 22 ∨ ¬ v 104 ∨ ¬ v 19 ∨ v 108 ∨ ¬ v 90 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b119 : v 119 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b87 : v 87 := u2x1 h.g5.c737 (neg2 b119)
  have b31 : v 31 := u3x2 h.g5.c742 (neg2 b119) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b29 : ¬ v 29 := u4x2 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b31)
  have b15 : ¬ v 15 := u4x0 h.g2.c277 (neg2 b19) (neg2 b36) (neg2 b40)
  have b143 : v 143 := u5x2 (d2322 v h) b29 b108 (neg2 b86) (neg2 b90)
  exact u3x3 h.g6.c899 (neg2 b143) (neg2 b77) b15

theorem d3163 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 54 ∨ ¬ v 24 ∨ ¬ v 22 ∨ ¬ v 104 ∨ v 201 ∨ v 128 ∨ v 198 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b129 : ¬ v 129 := u4x0 (d3056 v h) (neg2 b29) (neg2 b104) (neg2 b36)
  have b31 : ¬ v 31 := u4x3 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b29)
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3164 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 179 ∨ ¬ v 104 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b26 : ¬ v 26 := u8x0 (d3160 v h) (neg2 b179) (neg2 b104) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b85 : ¬ v 85 := u3x1 h.g4.c639 (neg2 b104) b26
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b94 : ¬ v 94 := u7x0 (d3161 v h) (neg2 b22) (neg2 b78) (neg2 b179) (neg2 b86) (neg2 b90) (neg2 b60)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b6 : ¬ v 6 := u4x1 h.g1.c149 (neg2 b3) (neg2 b22) (neg2 b24)
  have b150 : ¬ v 150 := u3x1 h.g8.c1183 (neg2 b189) b6
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b119 : ¬ v 119 := u9x0 (d3162 v h) (neg2 b24) (neg2 b77) (neg2 b22) (neg2 b104) (neg2 b19) b108 (neg2 b90) (neg2 b36)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b29 : ¬ v 29 := u9x0 (d3163 v h) (neg2 b54) (neg2 b24) (neg2 b22) (neg2 b104) b201 b128 b198 (neg2 b36)
  have b143 : v 143 := u5x2 (d2322 v h) b29 b108 (neg2 b86) (neg2 b90)
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b8 : ¬ v 8 := u4x1 h.g1.c129 (neg2 b3) (neg2 b15) (neg2 b18)
  have b31 : v 31 := u3x2 h.g12.c1767 (neg2 b247) (neg2 b54)
  have b32 : ¬ v 32 := u4x1 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b46)
  have b155 : ¬ v 155 := u3x1 h.g8.c1184 (neg2 b189) b8
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b55 : ¬ v 55 := u3x1 h.g12.c1768 (neg2 b247) b32
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d3165 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 104 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b26 : ¬ v 26 := u8x0 (d3160 v h) (neg2 b179) (neg2 b104) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b85 : ¬ v 85 := u3x1 h.g4.c639 (neg2 b104) b26
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b22 : ¬ v 22 := u8x0 (d3164 v h) (neg2 b179) (neg2 b104) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b18 : v 18 := u10x2 (d3158 v h) (neg2 b99) b22 (neg2 b179) (neg2 b86) (neg2 b19) b96 b80 (neg2 b90) (neg2 b60)
  have b29 : v 29 := u5x1 (d2651 v h) b22 (neg2 b90) (neg2 b86) (neg2 b78)
  have b143 : ¬ v 143 := u3x0 h.g6.c900 (neg2 b78) b22
  have b129 : ¬ v 129 := u4x0 (d3056 v h) (neg2 b29) (neg2 b104) (neg2 b36)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b46 : ¬ v 46 := u4x2 h.g2.c310 (neg2 b18) (neg2 b19) (neg2 b47)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b124 : ¬ v 124 := u3x0 h.g5.c774 (neg2 b88) b46
  have b195 : ¬ v 195 := u3x0 h.g9.c1261 (neg2 b56) b26
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d3167 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 216 ∨ ¬ v 56 ∨ ¬ v 170 ∨ v 192 ∨ v 212 ∨ ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 19 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b26 : v 26 := u3x2 h.g9.c1261 (neg2 b195) (neg2 b56)
  have b193 : ¬ v 193 := u4x2 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b195)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b28 : v 28 := u3x2 h.g11.c1478 (neg2 b217) (neg2 b170)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b21 : ¬ v 21 := u4x1 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b28)
  exact u3x3 h.g10.c1441 (neg2 b213) (neg2 b170) b21

theorem d3168 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 95 ∨ ¬ v 99 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b81 : v 81 := u2x1 h.g7.c989 (neg2 b158)
  have b25 : v 25 := u3x2 h.g7.c993 (neg2 b158) (neg2 b78)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  exact u4x4 h.g3.c369 (neg2 b24) (neg2 b25) (neg2 b45) (neg2 b46)

theorem d3173 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 170 ∨ ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 29 ∨ ¬ v 87 ∨ ¬ v 105 ∨ ¬ v 104 ∨ ¬ v 19 ∨ v 201 ∨ v 128 ∨ ¬ v 51 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b39 : ¬ v 39 := u4x2 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b40)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b129 : ¬ v 129 := u4x0 (d3056 v h) (neg2 b29) (neg2 b104) (neg2 b36)
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b15 : ¬ v 15 := u4x0 h.g2.c277 (neg2 b19) (neg2 b36) (neg2 b40)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b22 : ¬ v 22 := u9x3 (d3163 v h) (neg2 b29) (neg2 b54) (neg2 b24) (neg2 b104) b201 b128 b198 (neg2 b36)
  have b31 : v 31 := u3x2 h.g9.c1305 (neg2 b199) (neg2 b54)
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b31) (neg2 b36)
  have b195 : ¬ v 195 := u10x0 (d3167 v h) b216 (neg2 b56) (neg2 b170) b192 b212 (neg2 b95) (neg2 b99) (neg2 b19) (neg2 b51)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b251 : ¬ v 251 := u3x0 h.g12.c1804 (neg2 b54) b38
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  exact u3x3 h.g12.c1820 (neg2 b253) (neg2 b155) b39

theorem d3174 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b179 : ¬ v 179 := u7x0 (d3165 v h) (neg2 b104) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b6 : ¬ v 6 := u7x3 (d3054 v h) (neg2 b109) b80 (neg2 b3) (neg2 b104) (neg2 b51) (neg2 b36)
  have b100 : ¬ v 100 := u5x0 (d3131 v h) (neg2 b109) (neg2 b86) b102 (neg2 b36)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b94 : ¬ v 94 := u3x0 h.g4.c543 (neg2 b69) b6
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b33 : ¬ v 33 := u4x1 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b15 : ¬ v 15 := u4x0 h.g2.c277 (neg2 b19) (neg2 b36) (neg2 b40)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b39 : ¬ v 39 := u4x2 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b40)
  have b159 : ¬ v 159 := u3x0 h.g7.c1002 (neg2 b87) b39
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b54 : ¬ v 54 := u13x0 (d3173 v h) (neg2 b170) (neg2 b95) (neg2 b99) (neg2 b29) (neg2 b87) (neg2 b105) (neg2 b104) (neg2 b19) b201 b128 (neg2 b51) (neg2 b36)
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b195 : ¬ v 195 := u4x3 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b193)
  have b196 : ¬ v 196 := u4x3 h.g13.c2091 (neg2 b95) (neg2 b99) (neg2 b193)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b32 : v 32 := u3x2 h.g12.c1782 (neg2 b249) (neg2 b155)
  have b157 : v 157 := u4x3 (d2468 v h) b158 (neg2 b155) b159
  exact u7x7 (d2441 v h) (neg2 b18) (neg2 b29) (neg2 b178) (neg2 b157) (neg2 b32) (neg2 b99) (neg2 b51)

theorem d3175 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 90 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  exact u4x4 h.g3.c400 (neg2 b29) (neg2 b30) (neg2 b43) (neg2 b44)

theorem d3177 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 29 ∨ ¬ v 170 ∨ ¬ v 78 ∨ ¬ v 26 ∨ ¬ v 19 ∨ v 96 ∨ ¬ v 90 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : ¬ v 74 := u5x0 (d3175 v h) (neg2 b29) (neg2 b30) (neg2 b90) (neg2 b60)
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b28 : v 28 := u3x2 h.g7.c1087 (neg2 b173) (neg2 b78)
  have b21 : ¬ v 21 := u4x1 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b28)
  have b77 : ¬ v 77 := u3x1 h.g7.c1086 (neg2 b173) b21
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  exact u4x4 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d3178 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 109 ∨ ¬ v 56 ∨ v 220 ∨ ¬ v 29 ∨ v 104 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b218 : ¬ v 218 := u2x0 h.g11.c1481 (neg2 b51)
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b28 : v 28 := u3x2 h.g7.c1087 (neg2 b173) (neg2 b78)
  have b35 : v 35 := u3x2 h.g7.c1088 (neg2 b173) (neg2 b79)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b33 : ¬ v 33 := u4x2 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b35)
  have b43 : ¬ v 43 := u4x2 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b46)
  have b219 : ¬ v 219 := u3x0 h.g11.c1500 (neg2 b56) b33
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b88 : ¬ v 88 := u3x1 h.g5.c681 (neg2 b109) b43
  have b221 : v 221 := u5x4 h.g11.c1479 (neg2 b79) b218 b219 b220
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b165 : v 165 := u2x1 h.g11.c1509 (neg2 b221)
  exact u3x3 (d2470 v h) b169 (neg2 b165) b167

theorem d3182 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 172 ∨ v 29 ∨ ¬ v 99 ∨ ¬ v 103 ∨ ¬ v 19 ∨ v 201 ∨ v 96 ∨ v 108 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b218 : ¬ v 218 := u2x0 h.g11.c1481 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b28 : v 28 := u3x2 h.g7.c1087 (neg2 b173) (neg2 b78)
  have b35 : v 35 := u3x2 h.g7.c1088 (neg2 b173) (neg2 b79)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b47 : v 47 := u3x2 h.g4.c634 (neg2 b103) (neg2 b81)
  have b33 : ¬ v 33 := u4x2 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b35)
  have b21 : ¬ v 21 := u4x1 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b28)
  have b18 : ¬ v 18 := u4x0 h.g2.c310 (neg2 b19) (neg2 b46) (neg2 b47)
  have b77 : ¬ v 77 := u3x1 h.g7.c1086 (neg2 b173) b21
  have b193 : ¬ v 193 := u3x0 h.g9.c1232 (neg2 b170) b21
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b191 : ¬ v 191 := u2x0 h.g8.c1212 (neg2 b70)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b43 : ¬ v 43 := u4x2 h.g2.c298 (neg2 b15) (neg2 b19) (neg2 b47)
  have b179 : ¬ v 179 := u4x2 h.g13.c1903 (neg2 b60) (neg2 b94) (neg2 b192)
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b200 : ¬ v 200 := u7x1 (d2445 v h) (neg2 b99) (neg2 b32) (neg2 b178) b95 b18 (neg2 b51)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b88 : ¬ v 88 := u3x1 h.g5.c681 (neg2 b109) b43
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b219 : ¬ v 219 := u3x0 h.g11.c1500 (neg2 b56) b33
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b221 : v 221 := u5x4 h.g11.c1479 (neg2 b79) b218 b219 b220
  exact u2x2 h.g11.c1509 (neg2 b221) b165

theorem d3183 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 253 ∨ v 29 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b104 : ¬ v 104 := u6x0 (d3174 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b196 : ¬ v 196 := u4x2 h.g14.c2149 (neg2 b99) (neg2 b103) (neg2 b199)
  have b197 : ¬ v 197 := u4x2 h.g14.c2150 (neg2 b99) (neg2 b103) (neg2 b199)
  have b58 : v 58 := u2x1 h.g12.c1800 (neg2 b251)
  have b40 : v 40 := u3x2 h.g12.c1806 (neg2 b251) (neg2 b56)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b15 : ¬ v 15 := u4x0 h.g2.c277 (neg2 b19) (neg2 b36) (neg2 b40)
  have b21 : ¬ v 21 := u4x1 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b28)
  have b70 : ¬ v 70 := u3x1 h.g3.c463 (neg2 b60) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b191 : ¬ v 191 := u3x0 h.g8.c1218 (neg2 b58) b21
  have b94 : ¬ v 94 := u2x0 h.g4.c540 b70
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  exact u4x4 h.g13.c2120 (neg2 b95) (neg2 b103) (neg2 b193) (neg2 b199)

theorem d3184 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 255 ∨ v 221 ∨ v 253 ∨ ¬ v 99 ∨ ¬ v 103 ∨ ¬ v 19 ∨ v 96 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b218 : ¬ v 218 := u2x0 h.g11.c1481 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b196 : ¬ v 196 := u4x2 h.g14.c2149 (neg2 b99) (neg2 b103) (neg2 b199)
  have b197 : ¬ v 197 := u4x2 h.g14.c2150 (neg2 b99) (neg2 b103) (neg2 b199)
  have b35 : v 35 := u3x2 h.g9.c1308 (neg2 b199) (neg2 b58)
  have b47 : v 47 := u3x2 h.g13.c1844 (neg2 b255) (neg2 b56)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b46 : v 46 := u3x2 h.g13.c1843 (neg2 b255) (neg2 b55)
  have b33 : ¬ v 33 := u4x2 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b35)
  have b18 : ¬ v 18 := u4x0 h.g2.c310 (neg2 b19) (neg2 b46) (neg2 b47)
  have b219 : ¬ v 219 := u3x0 h.g11.c1500 (neg2 b56) b33
  have b77 : ¬ v 77 := u3x1 h.g4.c591 (neg2 b99) b18
  have b220 : v 220 := u5x3 h.g11.c1479 (neg2 b79) b218 b219 b221
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b130 : v 130 := u2x1 h.g11.c1502 (neg2 b220)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b87 : v 87 := u2x1 h.g6.c831 (neg2 b134)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b40 : ¬ v 40 := u4x3 h.g2.c277 (neg2 b15) (neg2 b19) (neg2 b36)
  exact u3x3 h.g12.c1806 (neg2 b251) (neg2 b56) b40

theorem d3186 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 47 ∨ ¬ v 255 ∨ ¬ v 88 ∨ ¬ v 140 ∨ v 104 ∨ v 96 ∨ v 118 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b70 : ¬ v 70 := u3x1 h.g3.c463 (neg2 b60) b15
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b94 : ¬ v 94 := u2x0 h.g4.c540 b70
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b45 : ¬ v 45 := u4x2 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b47)
  have b54 : ¬ v 54 := u3x1 h.g13.c1842 (neg2 b255) b45
  have b119 : ¬ v 119 := u3x0 h.g5.c743 (neg2 b88) b45
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  exact u2x2 h.g8.c1219 (neg2 b192) b115

theorem d3187 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 47 ∨ ¬ v 200 ∨ ¬ v 255 ∨ ¬ v 88 ∨ ¬ v 78 ∨ ¬ v 26 ∨ ¬ v 103 ∨ v 118 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b193 : ¬ v 193 := u4x2 h.g13.c2121 (neg2 b95) (neg2 b103) (neg2 b200)
  have b45 : ¬ v 45 := u4x2 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b47)
  have b54 : ¬ v 54 := u3x1 h.g13.c1842 (neg2 b255) b45
  have b119 : ¬ v 119 := u3x0 h.g5.c743 (neg2 b88) b45
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  exact u2x2 h.g8.c1219 (neg2 b192) b115

theorem d3188 (v : Nat → Prop) (h : Inputs v) : v 253 ∨ v 29 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b253 : ¬ v 253 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b104 : ¬ v 104 := u6x0 (d3174 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b105 : ¬ v 105 := u8x0 (d3183 v h) b253 b29 (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b221 : ¬ v 221 := u3x0 h.g11.c1510 (neg2 b140) b29
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b199 : ¬ v 199 := u10x0 (d3184 v h) (neg2 b255) b221 b253 (neg2 b99) (neg2 b103) (neg2 b19) b96 (neg2 b60) (neg2 b36)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b47 : v 47 := u3x2 h.g6.c805 (neg2 b129) (neg2 b88)
  have b15 : v 15 := u9x0 (d3186 v h) (neg2 b47) (neg2 b255) (neg2 b88) (neg2 b140) b104 b96 b118 (neg2 b60)
  have b95 : ¬ v 95 := u10x0 (d3187 v h) (neg2 b47) (neg2 b200) (neg2 b255) (neg2 b88) (neg2 b78) (neg2 b26) (neg2 b103) b118 b190
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b37 : ¬ v 37 := u4x3 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36)
  have b148 : ¬ v 148 := u3x0 h.g6.c931 (neg2 b78) b23
  have b149 : ¬ v 149 := u3x0 h.g6.c940 (neg2 b87) b37
  exact u4x4 (d2466 v h) b148 (neg2 b145) b149 b147

theorem d3189 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b104 : ¬ v 104 := u6x0 (d3174 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b218 : ¬ v 218 := u2x0 h.g11.c1481 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b253 : v 253 := u7x0 (d3188 v h) b29 (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b172 : v 172 := u10x1 (d3182 v h) (neg2 b170) b29 (neg2 b99) (neg2 b103) (neg2 b19) b201 b96 b108 (neg2 b60)
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  have b13 : v 13 := u3x2 h.g7.c1077 (neg2 b172) (neg2 b51)
  have b14 : v 14 := u3x2 h.g7.c1078 (neg2 b172) (neg2 b69)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b94 : ¬ v 94 := u5x0 (d2257 v h) (neg2 b14) (neg2 b13) (neg2 b51) (neg2 b69)
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b219 : ¬ v 219 := u3x0 h.g11.c1500 (neg2 b56) b33
  have b221 : v 221 := u5x4 h.g11.c1479 (neg2 b79) b218 b219 b220
  have b165 : v 165 := u2x1 h.g11.c1509 (neg2 b221)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b41 : v 41 := u3x2 h.g12.c1822 (neg2 b253) (neg2 b165)
  have b12 : v 12 := u3x2 h.g7.c1046 (neg2 b167) (neg2 b69)
  exact u4x4 h.g1.c194 (neg2 b3) (neg2 b12) (neg2 b36) (neg2 b41)

theorem d3190 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 152 ∨ v 15 ∨ v 25 ∨ v 22 ∨ v 17 ∨ v 158 ∨ ¬ v 77 ∨ v 157 ∨ v 39 ∨ ¬ v 78 ∨ ¬ v 26 ∨ ¬ v 19 ∨ v 108 ∨ ¬ v 90 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b143 : ¬ v 143 := u3x0 h.g6.c900 (neg2 b78) b22
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b109 : v 109 := u7x3 (d2270 v h) (neg2 b90) b143 b108 b144 (neg2 b60) b176
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b251 : ¬ v 251 := u3x0 h.g12.c1805 (neg2 b55) b39
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b28 : v 28 := u3x2 h.g11.c1478 (neg2 b217) (neg2 b170)
  have b21 : v 21 := u3x2 h.g10.c1441 (neg2 b213) (neg2 b170)
  exact u4x4 h.g2.c251 (neg2 b19) (neg2 b21) (neg2 b26) (neg2 b28)

theorem d3191 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ v 253 ∨ ¬ v 88 ∨ v 152 ∨ v 38 ∨ v 17 ∨ ¬ v 31 ∨ ¬ v 77 ∨ ¬ v 29 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b154 : ¬ v 154 := u3x0 h.g7.c971 (neg2 b87) b38
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b31) (neg2 b43)
  have b54 : ¬ v 54 := u3x1 h.g12.c1804 (neg2 b251) b38
  have b119 : ¬ v 119 := u3x0 h.g5.c743 (neg2 b88) b45
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  exact u7x7 (d3105 v h) b191 b152 b154 (neg2 b77) b17 b119 b190

theorem d3192 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b104 : ¬ v 104 := u6x0 (d3174 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b29 : v 29 := u6x0 (d3189 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b32) (neg2 b36)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b31) (neg2 b36)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b173 : ¬ v 173 := u5x0 (d2816 v h) (neg2 b18) (neg2 b79) (neg2 b32) (neg2 b77)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b88 : v 88 := u16x0 (d3190 v h) b152 b15 b25 b22 b17 b158 (neg2 b77) b157 b39 (neg2 b78) (neg2 b26) (neg2 b19) b108 (neg2 b90) (neg2 b60)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b109 : ¬ v 109 := u10x0 (d3191 v h) b253 (neg2 b88) b152 b38 b17 (neg2 b31) (neg2 b77) (neg2 b29) (neg2 b51)
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b47 : ¬ v 47 := u9x1 (d3186 v h) b15 (neg2 b255) (neg2 b88) (neg2 b140) b104 b96 b118 (neg2 b60)
  have b129 : ¬ v 129 := u3x0 h.g6.c805 (neg2 b88) b47
  have b56 : ¬ v 56 := u3x1 h.g13.c1844 (neg2 b255) b47
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

end Cached8101.FiveSquare
