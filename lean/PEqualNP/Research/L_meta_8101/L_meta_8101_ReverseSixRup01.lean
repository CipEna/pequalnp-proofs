import PEqualNP.Research.L_meta_8101.L_meta_8101_ReverseSixRup00

namespace Cached8101.SixReverse

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d1529 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 63 ∨ v 86 ∨ ¬ v 9 ∨ v 95 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u6x1 (d1206 v h) (neg2 b63) b95 (neg2 b2) (neg2 b9) (neg2 b84)
  have b47 : v 47 := u4x0 (d1142 v h) b95 (neg2 b63) (neg2 b84)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b44 : ¬ v 44 := u4x2 h.g0.c98 (neg2 b2) (neg2 b9) (neg2 b47)
  exact u3x3 h.g3.c481 (neg2 b87) (neg2 b84) b44

theorem d1532 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 114 ∨ v 99 ∨ v 133 ∨ v 116 ∨ v 1 ∨ ¬ v 53 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  exact u8x8 (d1417 v h) b1 b99 b133 b131 b116 (neg2 b50) b97 b114

theorem d1534 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 121 ∨ v 1 ∨ ¬ v 50 ∨ v 116 ∨ v 104 ∨ v 138 ∨ ¬ v 21 ∨ ¬ v 79 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b13 : ¬ v 13 := u4x0 h.g1.c197 (neg2 b15) (neg2 b19) (neg2 b21)
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  exact u8x8 (d1532 v h) b13 b114 b99 b133 b116 b1 (neg2 b53) (neg2 b50)

theorem d1535 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 54 ∨ v 76 ∨ v 115 ∨ v 98 ∨ v 132 ∨ v 1 ∨ v 116 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b75 : ¬ v 75 := u3x0 h.g2.c443 (neg2 b54) b13
  have b49 : ¬ v 49 := u8x6 (d1473 v h) b1 b116 b99 b133 b132 b115 b98
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  exact u2x2 h.g2.c433 (neg2 b74) b49

theorem d1537 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 15 ∨ v 119 ∨ v 101 ∨ v 135 ∨ v 86 ∨ v 118 ∨ ¬ v 20 ∨ ¬ v 79 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b102 : ¬ v 102 := u3x0 h.g4.c602 (neg2 b79) b14
  have b136 : ¬ v 136 := u3x0 h.g6.c852 (neg2 b79) b14
  have b87 : ¬ v 87 := u3x0 h.g3.c476 (neg2 b79) b14
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b4 : v 4 := u8x0 (d1134 v h) b119 b136 b102 b118 b101 b135 (neg2 b51)
  have b6 : ¬ v 6 := u4x1 h.g0.c126 (neg2 b4) (neg2 b20) (neg2 b21)
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d1546 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 91 ∨ v 62 ∨ ¬ v 54 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  have b118 : ¬ v 118 := u2x0 h.g5.c716 b62
  have b86 : ¬ v 86 := u3x0 h.g3.c468 (neg2 b54) b14
  have b119 : ¬ v 119 := u3x0 h.g5.c727 (neg2 b79) b14
  have b102 : ¬ v 102 := u3x0 h.g4.c602 (neg2 b79) b14
  have b136 : ¬ v 136 := u3x0 h.g6.c852 (neg2 b79) b14
  have b87 : ¬ v 87 := u3x0 h.g3.c476 (neg2 b79) b14
  have b101 : ¬ v 101 := u3x0 h.g4.c594 (neg2 b54) b14
  have b135 : ¬ v 135 := u3x0 h.g6.c844 (neg2 b54) b14
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b4 : v 4 := u8x0 (d1134 v h) b119 b136 b102 b118 b101 b135 (neg2 b51)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  exact u4x4 h.g1.c172 (neg2 b4) (neg2 b8) (neg2 b38) (neg2 b40)

theorem d1549 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 19 ∨ v 137 ∨ ¬ v 3 ∨ ¬ v 13 ∨ ¬ v 54 ∨ ¬ v 79 ∨ ¬ v 55 ∨ v 121 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : ¬ v 21 := u4x3 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d1550 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 137 ∨ v 139 ∨ ¬ v 2 ∨ v 88 ∨ ¬ v 50 ∨ ¬ v 54 ∨ ¬ v 14 ∨ ¬ v 51 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b90 : ¬ v 90 := u3x0 h.g3.c501 (neg2 b78) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b15 : v 15 := u8x0 (d1123 v h) b139 b122 b120 b105 b103 b137 (neg2 b54)
  have b5 : v 5 := u3x2 h.g3.c492 (neg2 b89) (neg2 b50)
  exact u4x4 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14) (neg2 b15)

theorem d1553 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 51 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u4x4 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d1555 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 74 ∨ ¬ v 1 ∨ v 105 ∨ v 122 ∨ v 139 ∨ v 15 ∨ ¬ v 54 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d1556 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 77 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b2 : v 2 := u3x2 h.g3.c475 (neg2 b87) (neg2 b77)
  exact u4x4 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b13) (neg2 b14)

theorem d1558 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 74 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : ¬ v 31 := u4x2 h.g0.c62 (neg2 b1) (neg2 b5) (neg2 b33)
  have b60 : ¬ v 60 := u3x2 (d1361 v h) (neg2 b33) (neg2 b86)
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  exact u2x2 h.g2.c426 b59 b60

theorem d1559 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 55 ∨ ¬ v 74 ∨ ¬ v 1 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u5x5 (d1314 v h) (neg2 b55) (neg2 b1) (neg2 b74) (neg2 b9) (neg2 b94)

theorem d1562 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 54 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b15 : ¬ v 15 := u4x2 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b17)
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d1563 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 74 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b35)
  have b31 : ¬ v 31 := u4x2 h.g0.c64 (neg2 b1) (neg2 b9) (neg2 b35)
  have b60 : ¬ v 60 := u3x1 h.g3.c496 (neg2 b89) b33
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  exact u2x2 h.g2.c426 b59 b60

theorem d1566 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 74 ∨ ¬ v 1 ∨ ¬ v 91 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u5x5 (d1474 v h) (neg2 b91) (neg2 b37) (neg2 b61) (neg2 b1) (neg2 b49)

theorem d1574 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 45 ∨ ¬ v 64 ∨ ¬ v 15 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  exact u4x4 h.g1.c261 (neg2 b14) (neg2 b15) (neg2 b44) (neg2 b45)

theorem d1577 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 2 ∨ ¬ v 52 ∨ ¬ v 77 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x1 h.g0.c111 (neg2 b4) (neg2 b14) (neg2 b15)
  have b5 : ¬ v 5 := u4x1 h.g0.c21 (neg2 b2) (neg2 b14) (neg2 b15)
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d1582 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 16 ∨ ¬ v 57 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 54 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b15 : ¬ v 15 := u4x2 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b16)
  have b27 : v 27 := u5x4 (d1412 v h) (neg2 b81) (neg2 b57) b15 (neg2 b54)
  have b14 : ¬ v 14 := u4x2 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b16)
  have b26 : ¬ v 26 := u4x2 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b27)
  have b118 : ¬ v 118 := u3x0 h.g5.c719 (neg2 b54) b14
  have b101 : ¬ v 101 := u3x0 h.g4.c594 (neg2 b54) b14
  have b135 : ¬ v 135 := u3x0 h.g6.c844 (neg2 b54) b14
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  have b102 : ¬ v 102 := u3x0 h.g4.c604 (neg2 b81) b26
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  have b119 : ¬ v 119 := u3x0 h.g5.c729 (neg2 b81) b26
  have b70 : v 70 := u7x1 (d1187 v h) b26 b101 b118 (neg2 b57) b119 b102
  exact u4x4 h.g6.c832 (neg2 b70) b134 b135 b136

theorem d1584 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 92 ∨ ¬ v 86 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b2 : ¬ v 2 := u4x0 h.g0.c22 (neg2 b7) (neg2 b14) (neg2 b16)
  have b4 : ¬ v 4 := u4x0 h.g0.c112 (neg2 b8) (neg2 b14) (neg2 b16)
  exact u4x4 (d1293 v h) b2 b4 (neg2 b77) (neg2 b86)

theorem d1585 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 4 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  exact u5x5 (d1280 v h) (neg2 b92) (neg2 b4) (neg2 b26) (neg2 b58) (neg2 b52)

theorem d1587 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 98 ∨ ¬ v 4 ∨ ¬ v 77 ∨ ¬ v 49 ∨ ¬ v 20 ∨ ¬ v 56 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u5x0 (d1230 v h) b1 (neg2 b52) (neg2 b49) (neg2 b77)
  have b19 : ¬ v 19 := u4x2 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b20)
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b115 : ¬ v 115 := u3x0 h.g5.c695 (neg2 b56) b19
  exact u6x6 (d1154 v h) b1 (neg2 b49) b98 b115 b132 (neg2 b77)

theorem d1588 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 77 ∨ ¬ v 81 ∨ ¬ v 49 ∨ v 89 ∨ ¬ v 92 ∨ ¬ v 86 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b4 : v 4 := u4x1 (d1293 v h) b2 (neg2 b77) (neg2 b86)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b60 : ¬ v 60 := u4x3 (d1362 v h) (neg2 b92) (neg2 b4) (neg2 b86)
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b58 : ¬ v 58 := u4x0 (d1585 v h) (neg2 b4) (neg2 b92) (neg2 b86)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b27 : v 27 := u4x0 (d1254 v h) (neg2 b57) (neg2 b81) b89
  have b1 : v 1 := u8x0 (d1587 v h) b98 (neg2 b4) (neg2 b77) (neg2 b49) (neg2 b20) (neg2 b56) (neg2 b52)
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b74 : ¬ v 74 := u3x0 h.g2.c437 (neg2 b57) b25
  have b76 : ¬ v 76 := u3x0 h.g3.c453 (neg2 b81) b25
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d1590 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 1 ∨ ¬ v 81 ∨ ¬ v 58 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b133 : ¬ v 133 := u3x0 h.g6.c829 (neg2 b81) b25
  have b99 : ¬ v 99 := u3x0 h.g4.c579 (neg2 b81) b25
  have b116 : ¬ v 116 := u3x0 h.g5.c704 (neg2 b81) b25
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  exact u8x8 (d1473 v h) b1 b116 b99 b133 b132 b115 (neg2 b49) b98

theorem d1591 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 15 ∨ ¬ v 88 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  exact u5x5 (d1486 v h) (neg2 b74) (neg2 b15) (neg2 b33) (neg2 b53) (neg2 b59)

theorem d1592 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  exact u5x5 (d1301 v h) (neg2 b92) (neg2 b26) (neg2 b58) (neg2 b32) (neg2 b60)

theorem d1593 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 89 ∨ ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x1 (d1585 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b88 : ¬ v 88 := u4x2 (d1591 v h) (neg2 b59) (neg2 b15) (neg2 b74)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b16 : ¬ v 16 := u4x1 h.g1.c217 (neg2 b14) (neg2 b26) (neg2 b28)
  have b13 : ¬ v 13 := u4x0 h.g1.c226 (neg2 b14) (neg2 b31) (neg2 b32)
  have b54 : ¬ v 54 := u3x1 h.g3.c519 (neg2 b92) b16
  have b53 : ¬ v 53 := u3x1 h.g2.c435 (neg2 b74) b13
  exact u2x2 h.g2.c423 b53 b54

theorem d1594 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  exact u4x4 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d1595 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b75 : ¬ v 75 := u5x0 (d1594 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b4 : ¬ v 4 := u4x1 (d1585 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b74 : ¬ v 74 := u8x0 (d1593 v h) b89 (neg2 b15) (neg2 b32) (neg2 b58) (neg2 b59) (neg2 b92) (neg2 b86)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b7 : ¬ v 7 := u4x1 h.g0.c52 (neg2 b2) (neg2 b26) (neg2 b28)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b33 : ¬ v 33 := u7x3 (d1342 v h) (neg2 b77) b4 (neg2 b49) b89 (neg2 b32) (neg2 b86)
  have b88 : ¬ v 88 := u3x0 h.g3.c488 (neg2 b59) b33
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  exact u4x4 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14) (neg2 b15)

theorem d1596 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b89 : v 89 := u7x0 (d1595 v h) (neg2 b15) (neg2 b32) (neg2 b58) (neg2 b59) (neg2 b92) (neg2 b86)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  exact u4x4 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20) (neg2 b21)

theorem d1597 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  exact u4x4 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d1598 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b15 : ¬ v 15 := u6x0 (d1596 v h) (neg2 b32) (neg2 b58) (neg2 b59) (neg2 b92) (neg2 b86)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b89 : ¬ v 89 := u5x0 (d1597 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b4 : ¬ v 4 := u4x1 (d1585 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g2.c291 (neg2 b20) (neg2 b21) (neg2 b32)
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b88 : ¬ v 88 := u3x0 h.g3.c488 (neg2 b59) b33
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b53 : ¬ v 53 := u6x1 (d1260 v h) b15 (neg2 b79) b121 b138 b104
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b16 : ¬ v 16 := u4x1 h.g1.c217 (neg2 b14) (neg2 b26) (neg2 b28)
  exact u3x3 h.g3.c519 (neg2 b92) (neg2 b54) b16

theorem d1599 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 33 ∨ v 137 ∨ v 120 ∨ v 103 ∨ ¬ v 32 ∨ v 89 ∨ v 75 ∨ v 4 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : ¬ v 49 := u7x2 (d1342 v h) (neg2 b77) b4 (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b50 : ¬ v 50 := u9x0 (d1274 v h) b120 b137 b103 (neg2 b77) b75 (neg2 b33) (neg2 b32) (neg2 b86)
  exact u2x2 h.g2.c421 b49 b50

theorem d1600 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b21 : ¬ v 21 := u6x0 (d1598 v h) (neg2 b32) (neg2 b58) b60 (neg2 b92) (neg2 b86)
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b15 : ¬ v 15 := u6x0 (d1596 v h) (neg2 b32) (neg2 b58) (neg2 b59) (neg2 b92) (neg2 b86)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b89 : ¬ v 89 := u5x0 (d1597 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b75 : ¬ v 75 := u5x0 (d1594 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b4 : ¬ v 4 := u4x1 (d1585 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b16 : ¬ v 16 := u4x1 h.g1.c217 (neg2 b14) (neg2 b26) (neg2 b28)
  have b54 : ¬ v 54 := u3x1 h.g3.c519 (neg2 b92) b16
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b79 : ¬ v 79 := u6x2 (d1260 v h) b15 (neg2 b53) b121 b138 b104
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b77 : ¬ v 77 := u10x0 (d1599 v h) (neg2 b33) b137 b120 b103 (neg2 b32) b89 b75 b4 (neg2 b86)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  exact u4x4 h.g1.c226 (neg2 b13) (neg2 b14) (neg2 b31) (neg2 b32)

theorem d1601 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  exact u4x4 h.g2.c352 (neg2 b26) (neg2 b28) (neg2 b38) (neg2 b40)

theorem d1602 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : ¬ v 62 := u4x0 (d1601 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b60 : ¬ v 60 := u4x0 (d1592 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b89 : ¬ v 89 := u5x0 (d1597 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b75 : ¬ v 75 := u5x0 (d1594 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b4 : ¬ v 4 := u4x1 (d1585 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b15 : ¬ v 15 := u6x0 (d1596 v h) (neg2 b32) (neg2 b58) (neg2 b59) (neg2 b92) (neg2 b86)
  have b14 : ¬ v 14 := u6x0 (d1600 v h) (neg2 b32) (neg2 b58) b60 (neg2 b92) (neg2 b86)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b79 : ¬ v 79 := u4x2 (d1298 v h) b14 b4 (neg2 b86)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b74 : ¬ v 74 := u4x0 (d1445 v h) (neg2 b61) (neg2 b59) (neg2 b88)
  have b77 : ¬ v 77 := u10x0 (d1599 v h) (neg2 b33) b137 b120 b103 (neg2 b32) b89 b75 b4 (neg2 b86)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  exact u2x2 h.g3.c449 (neg2 b76) b77

theorem d1603 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 38 ∨ v 94 ∨ ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u4x0 (d1601 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b134 : ¬ v 134 := u3x0 h.g6.c840 (neg2 b61) b38
  have b100 : ¬ v 100 := u3x0 h.g4.c589 (neg2 b61) b38
  have b60 : ¬ v 60 := u4x0 (d1592 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : ¬ v 32 := u4x0 (d1602 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b117 : ¬ v 117 := u3x0 h.g5.c714 (neg2 b59) b32
  have b115 : ¬ v 115 := u2x0 h.g5.c691 b62
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b75 : ¬ v 75 := u5x0 (d1594 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b4 : ¬ v 4 := u4x1 (d1585 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b74 : ¬ v 74 := u4x0 (d1445 v h) (neg2 b61) (neg2 b59) (neg2 b88)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b7 : ¬ v 7 := u4x1 h.g0.c52 (neg2 b2) (neg2 b26) (neg2 b28)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b9 : ¬ v 9 := u9x0 (d1452 v h) (neg2 b61) (neg2 b77) b75 (neg2 b2) (neg2 b49) b4 (neg2 b88) (neg2 b86)
  have b96 : ¬ v 96 := u3x0 h.g4.c550 (neg2 b77) b9
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b64 : ¬ v 64 := u4x3 (d1505 v h) (neg2 b95) (neg2 b92) (neg2 b52)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b1 : v 1 := u6x0 (d1154 v h) (neg2 b49) b98 b115 b132 (neg2 b77)
  have b43 : ¬ v 43 := u4x2 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b45)
  have b31 : ¬ v 31 := u4x2 h.g0.c62 (neg2 b1) (neg2 b5) (neg2 b33)
  have b37 : ¬ v 37 := u4x2 h.g0.c77 (neg2 b1) (neg2 b5) (neg2 b39)
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d1604 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 28 ∨ ¬ v 58 ∨ ¬ v 8 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g6.c871 (neg2 b138) (neg2 b58)
  have b6 : v 6 := u3x2 h.g6.c868 (neg2 b138) (neg2 b52)
  exact u4x4 h.g1.c145 (neg2 b6) (neg2 b8) (neg2 b27) (neg2 b28)

theorem d1605 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 90 ∨ ¬ v 14 ∨ ¬ v 15 ∨ v 4 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  exact u4x4 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14) (neg2 b15)

theorem d1606 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 14 ∨ ¬ v 53 ∨ ¬ v 15 ∨ ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b60 : ¬ v 60 := u4x0 (d1592 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : ¬ v 32 := u4x0 (d1602 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b134 : ¬ v 134 := u3x0 h.g6.c839 (neg2 b59) b32
  have b117 : ¬ v 117 := u3x0 h.g5.c714 (neg2 b59) b32
  have b62 : ¬ v 62 := u4x0 (d1601 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b75 : ¬ v 75 := u5x0 (d1594 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b4 : ¬ v 4 := u4x1 (d1585 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b77 : ¬ v 77 := u6x0 (d1605 v h) (neg2 b90) (neg2 b14) (neg2 b15) b4 (neg2 b86)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b33 : ¬ v 33 := u5x2 (d1486 v h) (neg2 b74) (neg2 b15) (neg2 b53) (neg2 b59)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b39 : ¬ v 39 := u4x3 h.g1.c242 (neg2 b13) (neg2 b15) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g1.c241 (neg2 b13) (neg2 b14) (neg2 b37)
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b100 : ¬ v 100 := u3x0 h.g4.c589 (neg2 b61) b38
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b136 : v 136 := u8x6 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b102
  have b64 : ¬ v 64 := u4x3 (d1505 v h) (neg2 b95) (neg2 b92) (neg2 b52)
  have b84 : v 84 := u2x1 h.g6.c849 (neg2 b136)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b45 : v 45 := u3x2 h.g3.c506 (neg2 b90) (neg2 b84)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  exact u4x4 h.g1.c257 (neg2 b13) (neg2 b15) (neg2 b43) (neg2 b45)

theorem d1607 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 53 ∨ ¬ v 15 ∨ ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u4x0 (d1601 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b89 : ¬ v 89 := u5x0 (d1597 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b90 : ¬ v 90 := u7x0 (d1606 v h) (neg2 b14) (neg2 b53) (neg2 b15) (neg2 b58) (neg2 b92) (neg2 b86)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b38 : ¬ v 38 := u4x2 h.g1.c246 (neg2 b14) (neg2 b15) (neg2 b39)
  exact u6x6 (d1603 v h) (neg2 b88) b38 b94 (neg2 b58) (neg2 b92) (neg2 b86)

theorem d1608 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 15 ∨ ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : ¬ v 62 := u4x0 (d1601 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b60 : ¬ v 60 := u4x0 (d1592 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b89 : ¬ v 89 := u5x0 (d1597 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b75 : ¬ v 75 := u5x0 (d1594 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b4 : ¬ v 4 := u4x1 (d1585 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b14 : ¬ v 14 := u6x0 (d1607 v h) (neg2 b53) (neg2 b15) (neg2 b58) (neg2 b92) (neg2 b86)
  have b79 : ¬ v 79 := u4x2 (d1298 v h) b14 b4 (neg2 b86)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b74 : ¬ v 74 := u4x3 (d1591 v h) (neg2 b59) (neg2 b15) (neg2 b88)
  have b94 : ¬ v 94 := u5x0 (d1503 v h) (neg2 b33) (neg2 b59) (neg2 b15) (neg2 b53)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b38 : v 38 := u6x1 (d1603 v h) (neg2 b88) b94 (neg2 b58) (neg2 b92) (neg2 b86)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b7 : ¬ v 7 := u4x1 h.g0.c52 (neg2 b2) (neg2 b26) (neg2 b28)
  have b49 : ¬ v 49 := u5x2 (d1437 v h) (neg2 b88) (neg2 b2) (neg2 b38) (neg2 b61)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  exact u2x2 h.g2.c421 b49 b50

theorem d1609 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  exact u4x4 h.g1.c217 (neg2 b14) (neg2 b16) (neg2 b26) (neg2 b28)

theorem d1610 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b4 : ¬ v 4 := u4x1 (d1585 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b60 : ¬ v 60 := u4x0 (d1592 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b62 : ¬ v 62 := u4x0 (d1601 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b75 : ¬ v 75 := u5x0 (d1594 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b89 : ¬ v 89 := u5x0 (d1597 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b121 : ¬ v 121 := u2x0 h.g5.c741 b62
  have b138 : ¬ v 138 := u5x0 (d1604 v h) (neg2 b28) (neg2 b58) (neg2 b8) (neg2 b52)
  have b54 : ¬ v 54 := u4x0 (d1609 v h) (neg2 b58) (neg2 b92) (neg2 b86)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b15 : ¬ v 15 := u5x1 (d1608 v h) (neg2 b53) (neg2 b58) (neg2 b92) (neg2 b86)
  have b79 : ¬ v 79 := u6x2 (d1260 v h) b15 (neg2 b53) b121 b138 b104
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b74 : ¬ v 74 := u4x0 (d1445 v h) (neg2 b61) (neg2 b59) (neg2 b88)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b7 : ¬ v 7 := u4x1 h.g0.c52 (neg2 b2) (neg2 b26) (neg2 b28)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b38 : ¬ v 38 := u5x3 (d1437 v h) (neg2 b88) (neg2 b2) (neg2 b49) (neg2 b61)
  have b94 : ¬ v 94 := u6x0 (d1448 v h) (neg2 b5) (neg2 b49) (neg2 b2) (neg2 b86) (neg2 b39)
  exact u6x6 (d1603 v h) (neg2 b88) b38 b94 (neg2 b58) (neg2 b92) (neg2 b86)

theorem d1611 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 27 ∨ v 90 ∨ v 15 ∨ v 54 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b5 : ¬ v 5 := u4x1 h.g0.c51 (neg2 b2) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  exact u7x7 (d1426 v h) b54 b139 b105 b122 b5 b90 b15

theorem d1613 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 27 ∨ ¬ v 91 ∨ ¬ v 88 ∨ ¬ v 28 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g2.c355 (neg2 b27) (neg2 b28) (neg2 b39) (neg2 b40)

theorem d1614 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 91 ∨ ¬ v 75 ∨ ¬ v 88 ∨ ¬ v 28 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b63 : ¬ v 63 := u4x0 (d1399 v h) (neg2 b57) (neg2 b88) (neg2 b91)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b61 : ¬ v 61 := u5x0 (d1613 v h) (neg2 b27) (neg2 b91) (neg2 b88) (neg2 b28)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  exact u4x4 h.g2.c406 (neg2 b37) (neg2 b38) (neg2 b43) (neg2 b44)

theorem d1615 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 62 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  exact u4x4 h.g2.c346 (neg2 b25) (neg2 b26) (neg2 b37) (neg2 b38)

theorem d1616 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 75 ∨ v 137 ∨ v 103 ∨ v 120 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : ¬ v 50 := u7x5 (d985 v h) b5 b75 b120 b103 (neg2 b88) b137
  exact u2x2 h.g2.c421 b49 b50

theorem d1619 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 2 ∨ ¬ v 91 ∨ v 101 ∨ v 118 ∨ v 135 ∨ v 86 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b136 : ¬ v 136 := u3x0 h.g6.c850 (neg2 b77) b2
  have b119 : ¬ v 119 := u3x0 h.g5.c725 (neg2 b77) b2
  have b102 : ¬ v 102 := u3x0 h.g4.c600 (neg2 b77) b2
  have b87 : ¬ v 87 := u3x0 h.g3.c475 (neg2 b77) b2
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b4 : v 4 := u8x0 (d1134 v h) b119 b136 b102 b118 b101 b135 (neg2 b51)
  exact u4x4 h.g0.c112 (neg2 b4) (neg2 b8) (neg2 b14) (neg2 b16)

theorem d1622 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 78 ∨ ¬ v 52 ∨ v 137 ∨ v 103 ∨ v 120 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  exact u8x8 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b6 b137

theorem d1624 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 78 ∨ ¬ v 52 ∨ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u3x0 h.g3.c518 (neg2 b52) b8
  have b93 : ¬ v 93 := u3x0 h.g3.c526 (neg2 b78) b8
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d1629 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 121 ∨ v 104 ∨ v 6 ∨ ¬ v 15 ∨ v 120 ∨ v 138 ∨ ¬ v 78 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b103 : ¬ v 103 := u3x0 (d989 v h) (neg2 b88) (neg2 b74)
  have b137 : v 137 := u8x7 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b6
  have b63 : v 63 := u2x1 h.g6.c858 (neg2 b137)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  exact u4x4 h.g1.c257 (neg2 b13) (neg2 b15) (neg2 b43) (neg2 b45)

theorem d1630 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 28 ∨ ¬ v 8 ∨ ¬ v 52 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  exact u4x4 h.g0.c138 (neg2 b3) (neg2 b8) (neg2 b25) (neg2 b28)

theorem d1631 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 88 ∨ ¬ v 1 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  exact u4x4 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43) (neg2 b45)

theorem d1632 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 136 ∨ ¬ v 21 ∨ v 134 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 78 ∨ ¬ v 49 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c126 (neg2 b6) (neg2 b20) (neg2 b21)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b20) (neg2 b21)
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d1635 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 133 ∨ v 99 ∨ v 116 ∨ v 132 ∨ v 1 ∨ ¬ v 64 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b115 : ¬ v 115 := u3x0 h.g5.c698 (neg2 b64) b43
  have b98 : ¬ v 98 := u3x0 h.g4.c573 (neg2 b64) b43
  exact u8x8 (d1473 v h) b1 b116 b99 b133 b132 b115 (neg2 b49) b98

theorem d1636 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 1 ∨ ¬ v 78 ∨ ¬ v 49 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b132 : ¬ v 132 := u3x0 h.g6.c818 (neg2 b52) b3
  have b116 : ¬ v 116 := u3x0 h.g5.c701 (neg2 b78) b3
  have b99 : ¬ v 99 := u3x0 h.g4.c576 (neg2 b78) b3
  have b98 : ¬ v 98 := u3x0 h.g4.c568 (neg2 b52) b3
  have b115 : ¬ v 115 := u3x0 h.g5.c693 (neg2 b52) b3
  have b133 : v 133 := u8x3 (d1473 v h) b1 b116 b99 b132 b115 (neg2 b49) b98
  exact u3x3 h.g6.c826 (neg2 b133) (neg2 b78) b3

theorem d1644 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 88 ∨ v 137 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 74 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b103 : ¬ v 103 := u3x0 (d989 v h) (neg2 b88) (neg2 b74)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b6 : ¬ v 6 := u4x1 h.g0.c122 (neg2 b3) (neg2 b19) (neg2 b21)
  have b15 : ¬ v 15 := u4x2 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b16)
  have b120 : v 120 := u6x5 (d1622 v h) b6 (neg2 b78) (neg2 b52) b137 b103
  exact u3x3 h.g5.c736 (neg2 b120) (neg2 b53) b15

theorem d1648 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 15 ∨ ¬ v 89 ∨ ¬ v 81 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b57 : ¬ v 57 := u5x1 (d1412 v h) (neg2 b81) b15 (neg2 b54) b27
  exact u2x2 h.g2.c425 b57 b58

theorem d1649 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 86 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g1.c186 (neg2 b4) (neg2 b6) (neg2 b44) (neg2 b45)

theorem d1653 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 52 ∨ ¬ v 54 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d1656 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 63 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u4x4 h.g0.c94 (neg2 b1) (neg2 b9) (neg2 b43) (neg2 b47)

theorem d1659 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 4 ∨ ¬ v 81 ∨ ¬ v 86 ∨ v 135 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b26 : ¬ v 26 := u4x2 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b27)
  have b58 : ¬ v 58 := u3x1 h.g3.c470 (neg2 b86) b26
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  have b102 : ¬ v 102 := u3x0 h.g4.c604 (neg2 b81) b26
  have b119 : ¬ v 119 := u3x0 h.g5.c729 (neg2 b81) b26
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b100 : ¬ v 100 := u3x0 h.g4.c588 (neg2 b57) b26
  have b117 : ¬ v 117 := u3x0 h.g5.c713 (neg2 b57) b26
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  have b70 : v 70 := u8x1 (d1233 v h) (neg2 b89) b100 b117 b119 b102 (neg2 b4) (neg2 b86)
  exact u4x4 h.g6.c832 (neg2 b70) b134 b135 b136

theorem d1660 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 54 ∨ ¬ v 14 ∨ ¬ v 27 ∨ ¬ v 79 ∨ ¬ v 4 ∨ ¬ v 1 ∨ ¬ v 86 ∨ v 138 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b26 : ¬ v 26 := u4x2 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b27)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b58 : ¬ v 58 := u3x1 h.g3.c470 (neg2 b86) b26
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b5 : ¬ v 5 := u4x1 h.g0.c47 (neg2 b1) (neg2 b25) (neg2 b27)
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d1661 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 121 ∨ v 104 ∨ ¬ v 90 ∨ ¬ v 96 ∨ ¬ v 1 ∨ ¬ v 43 ∨ v 138 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b5 : ¬ v 5 := u4x1 h.g0.c47 (neg2 b1) (neg2 b25) (neg2 b27)
  have b45 : ¬ v 45 := u4x3 h.g2.c362 (neg2 b25) (neg2 b27) (neg2 b43)
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b84 : ¬ v 84 := u3x1 h.g3.c506 (neg2 b90) b45
  have b15 : v 15 := u8x6 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b137
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b83 : ¬ v 83 := u4x0 (d1261 v h) (neg2 b15) (neg2 b90) (neg2 b96)
  have b73 : ¬ v 73 := u4x0 h.g6.c857 b137 b138 b139
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b72 : ¬ v 72 := u4x0 h.g5.c732 b120 b121 b122
  have b71 : v 71 := u3x0 h.g2.c431 b72 b73
  have b105 : v 105 := u4x3 h.g4.c607 (neg2 b71) b103 b104
  have b82 : v 82 := u2x1 h.g5.c624 (neg2 b105)
  have b33 : v 33 := u3x2 h.g3.c504 (neg2 b90) (neg2 b82)
  have b35 : v 35 := u3x2 h.g4.c554 (neg2 b96) (neg2 b82)
  exact u4x4 h.g1.c236 (neg2 b15) (neg2 b17) (neg2 b33) (neg2 b35)

theorem d1662 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 1 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  exact u4x4 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b13) (neg2 b14)

theorem d1663 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 90 ∨ ¬ v 1 ∨ v 15 ∨ v 6 ∨ v 138 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u3x1 h.g3.c501 (neg2 b90) b6
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b85 : ¬ v 85 := u5x0 (d1662 v h) (neg2 b13) (neg2 b53) (neg2 b1) (neg2 b49)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  exact u6x6 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138 b104

theorem d1664 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 63 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g4.c609 (neg2 b103) (neg2 b49)
  have b45 : v 45 := u3x2 h.g5.c615 (neg2 b103) (neg2 b63)
  exact u4x4 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43) (neg2 b45)

theorem d1665 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 63 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g5.c734 (neg2 b120) (neg2 b49)
  have b45 : v 45 := u3x2 h.g5.c740 (neg2 b120) (neg2 b63)
  exact u4x4 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43) (neg2 b45)

theorem d1666 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 120 ∨ v 103 ∨ ¬ v 1 ∨ ¬ v 58 ∨ v 15 ∨ ¬ v 27 ∨ v 6 ∨ v 138 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b78 : ¬ v 78 := u3x1 h.g3.c501 (neg2 b90) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b53 : ¬ v 53 := u7x0 (d1663 v h) (neg2 b90) (neg2 b1) b15 b6 b138 (neg2 b74)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b71 : ¬ v 71 := u4x0 h.g4.c607 b103 b104 b105
  have b137 : v 137 := u7x6 (d1045 v h) b15 b71 b139 b122 b120 (neg2 b54)
  have b51 : ¬ v 51 := u3x1 h.g6.c860 (neg2 b137) b6
  have b5 : v 5 := u3x2 h.g6.c859 (neg2 b137) (neg2 b49)
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b55 : ¬ v 55 := u9x0 (d1555 v h) (neg2 b74) (neg2 b1) b105 b122 b139 b15 (neg2 b54) (neg2 b5)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b21 : ¬ v 21 := u4x1 h.g1.c276 (neg2 b20) (neg2 b26) (neg2 b27)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  exact u3x3 h.g3.c502 (neg2 b90) (neg2 b80) b21

theorem d1667 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 58 ∨ v 15 ∨ ¬ v 27 ∨ v 6 ∨ v 64 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b88 : ¬ v 88 := u4x1 (d1631 v h) (neg2 b63) (neg2 b1) (neg2 b74)
  have b103 : ¬ v 103 := u5x0 (d1664 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  have b120 : ¬ v 120 := u5x0 (d1665 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  have b90 : ¬ v 90 := u10x0 (d1666 v h) b120 b103 (neg2 b1) (neg2 b58) b15 (neg2 b27) b6 b138 (neg2 b74)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b52 : ¬ v 52 := u3x1 h.g3.c493 (neg2 b89) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b78 : ¬ v 78 := u7x5 (d1103 v h) b6 b104 b138 b121 (neg2 b51) b137
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  exact u4x4 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d1669 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 58 ∨ ¬ v 27 ∨ ¬ v 39 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  exact u4x4 h.g2.c355 (neg2 b27) (neg2 b28) (neg2 b39) (neg2 b40)

theorem d1670 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 85 ∨ ¬ v 63 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g0.c97 (neg2 b2) (neg2 b7) (neg2 b44) (neg2 b46)

theorem d1671 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 102 ∨ v 119 ∨ v 136 ∨ ¬ v 58 ∨ v 4 ∨ ¬ v 51 ∨ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b118 : ¬ v 118 := u3x0 h.g5.c721 (neg2 b58) b26
  have b101 : ¬ v 101 := u3x0 h.g4.c596 (neg2 b58) b26
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d1672 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 85 ∨ v 1 ∨ v 64 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b4 : ¬ v 4 := u4x1 h.g1.c181 (neg2 b3) (neg2 b43) (neg2 b44)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b19 : v 19 := u6x0 (d1305 v h) b97 (neg2 b80) b131 b114 (neg2 b74)
  have b20 : ¬ v 20 := u4x1 h.g2.c316 (neg2 b19) (neg2 b43) (neg2 b44)
  have b136 : ¬ v 136 := u3x0 h.g6.c853 (neg2 b80) b20
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b119 : ¬ v 119 := u3x0 h.g5.c728 (neg2 b80) b20
  have b102 : ¬ v 102 := u3x0 h.g4.c603 (neg2 b80) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d1673 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 44 ∨ ¬ v 85 ∨ ¬ v 43 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  exact u4x4 h.g2.c361 (neg2 b25) (neg2 b26) (neg2 b43) (neg2 b44)

theorem d1674 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b39 : v 39 := u3x2 h.g3.c497 (neg2 b89) (neg2 b62)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  exact u5x5 (d1669 v h) (neg2 b92) (neg2 b58) (neg2 b27) (neg2 b39) (neg2 b62)

theorem d1675 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 90 ∨ v 1 ∨ v 64 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b61 : ¬ v 61 := u4x2 (d1436 v h) (neg2 b63) (neg2 b74) (neg2 b85)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b91 : ¬ v 91 := u4x0 (d1670 v h) (neg2 b85) (neg2 b63) (neg2 b49)
  have b80 : ¬ v 80 := u5x0 (d1672 v h) (neg2 b85) b1 b64 (neg2 b74)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b57 : ¬ v 57 := u5x0 (d1673 v h) (neg2 b44) (neg2 b85) (neg2 b43) (neg2 b74)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b89 : ¬ v 89 := u4x0 (d1674 v h) (neg2 b58) (neg2 b92) (neg2 b62)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  exact u4x4 h.g0.c96 (neg2 b2) (neg2 b5) (neg2 b44) (neg2 b45)

theorem d1676 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 45 ∨ ¬ v 74 ∨ ¬ v 43 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  exact u4x4 h.g1.c182 (neg2 b3) (neg2 b6) (neg2 b43) (neg2 b45)

theorem d1677 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 74 ∨ ¬ v 43 ∨ ¬ v 78 ∨ ¬ v 88 ∨ v 120 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b103 : ¬ v 103 := u3x0 (d989 v h) (neg2 b88) (neg2 b74)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b1 : ¬ v 1 := u4x2 (d1631 v h) (neg2 b63) (neg2 b88) (neg2 b74)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b15 : ¬ v 15 := u4x1 h.g1.c257 (neg2 b13) (neg2 b43) (neg2 b45)
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b51 : ¬ v 51 := u5x0 (d1676 v h) (neg2 b45) (neg2 b74) (neg2 b43) (neg2 b88)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b3 : v 3 := u5x0 (d1636 v h) b1 (neg2 b78) (neg2 b49) (neg2 b52)
  exact u4x4 h.g1.c182 (neg2 b3) (neg2 b6) (neg2 b43) (neg2 b45)

theorem d1680 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 41 ∨ ¬ v 95 ∨ ¬ v 40 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  exact u4x4 h.g0.c88 (neg2 b7) (neg2 b9) (neg2 b40) (neg2 b41)

theorem d1682 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 41 ∨ ¬ v 95 ∨ ¬ v 40 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  exact u4x4 h.g1.c178 (neg2 b8) (neg2 b10) (neg2 b40) (neg2 b41)

theorem d1683 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 119 ∨ v 101 ∨ v 118 ∨ v 135 ∨ ¬ v 78 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d1685 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 79 ∨ ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d1686 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 95 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  exact u4x4 h.g1.c253 (neg2 b16) (neg2 b17) (neg2 b40) (neg2 b41)

theorem d1687 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 53 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d1688 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 78 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 49 ∨ v 89 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : ¬ v 74 := u5x0 (d1687 v h) (neg2 b14) (neg2 b4) (neg2 b53) (neg2 b51)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b79 : ¬ v 79 := u5x1 (d1685 v h) (neg2 b76) (neg2 b14) (neg2 b4) (neg2 b78)
  have b2 : v 2 := u4x0 (d956 v h) b86 (neg2 b77) (neg2 b49)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  exact u4x4 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4) (neg2 b6)

theorem d1689 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 120 ∨ ¬ v 74 ∨ ¬ v 88 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  exact u6x6 (d1677 v h) (neg2 b63) (neg2 b74) (neg2 b43) (neg2 b78) (neg2 b88) b120

theorem d1690 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 95 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g2.c418 (neg2 b40) (neg2 b41) (neg2 b46) (neg2 b47)

theorem d1691 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 79 ∨ ¬ v 53 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b85 : ¬ v 85 := u3x0 h.g3.c460 (neg2 b53) b14
  have b87 : ¬ v 87 := u3x0 h.g3.c476 (neg2 b79) b14
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d1694 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 1 ∨ ¬ v 77 ∨ v 132 ∨ ¬ v 49 ∨ ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b98 : ¬ v 98 := u3x0 h.g4.c570 (neg2 b56) b19
  have b115 : ¬ v 115 := u3x0 h.g5.c695 (neg2 b56) b19
  exact u6x6 (d1154 v h) b1 (neg2 b49) b98 b115 b132 (neg2 b77)

theorem d1696 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 85 ∨ ¬ v 63 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  exact u4x4 h.g0.c96 (neg2 b2) (neg2 b5) (neg2 b44) (neg2 b45)

theorem d1697 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 79 ∨ ¬ v 53 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d1700 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 118 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : ¬ v 32 := u5x3 (d1301 v h) (neg2 b92) (neg2 b26) (neg2 b58) (neg2 b60)
  exact u3x3 h.g5.c722 (neg2 b118) (neg2 b60) b32

theorem d1701 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 13 ∨ ¬ v 90 ∨ v 138 ∨ v 135 ∨ ¬ v 63 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 62 ∨ ¬ v 58 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : ¬ v 86 := u3x2 (d1610 v h) (neg2 b58) (neg2 b92)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b4 : ¬ v 4 := u5x2 (d1687 v h) (neg2 b74) (neg2 b14) (neg2 b53) (neg2 b51)
  have b44 : ¬ v 44 := u4x3 h.g1.c256 (neg2 b13) (neg2 b14) (neg2 b43)
  have b85 : ¬ v 85 := u3x0 h.g3.c465 (neg2 b63) b44
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b26 : v 26 := u8x0 (d1671 v h) b102 b119 b136 (neg2 b58) b4 (neg2 b51) b135
  have b38 : ¬ v 38 := u4x2 h.g2.c352 (neg2 b26) (neg2 b28) (neg2 b40)
  have b101 : ¬ v 101 := u3x0 h.g4.c597 (neg2 b62) b38
  have b118 : v 118 := u7x3 (d1683 v h) b4 b119 b101 b135 (neg2 b78) (neg2 b51)
  have b20 : v 20 := u3x2 h.g5.c720 (neg2 b118) (neg2 b56)
  have b60 : ¬ v 60 := u5x0 (d1700 v h) (neg2 b118) (neg2 b26) (neg2 b58) (neg2 b92)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b121 : v 121 := u6x3 (d1260 v h) b15 (neg2 b53) (neg2 b79) b138 b104
  have b27 : v 27 := u3x2 h.g5.c746 (neg2 b121) (neg2 b58)
  have b21 : v 21 := u3x2 h.g5.c745 (neg2 b121) (neg2 b56)
  exact u4x4 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d1702 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 119 ∨ v 101 ∨ v 118 ∨ ¬ v 19 ∨ ¬ v 2 ∨ ¬ v 76 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 90 ∨ v 135 ∨ ¬ v 63 ∨ ¬ v 51 ∨ v 86 ∨ ¬ v 23 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b78 : ¬ v 78 := u7x5 (d1683 v h) b4 b119 b101 b118 b135 (neg2 b51)
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b43 : ¬ v 43 := u4x2 h.g1.c256 (neg2 b13) (neg2 b14) (neg2 b44)
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b102 : v 102 := u8x3 (d1134 v h) b4 b119 b136 b118 b101 b135 (neg2 b51)
  have b82 : v 82 := u2x1 h.g4.c599 (neg2 b102)
  have b33 : v 33 := u3x2 h.g3.c504 (neg2 b90) (neg2 b82)
  have b31 : v 31 := u3x2 h.g3.c454 (neg2 b76) (neg2 b82)
  have b32 : ¬ v 32 := u4x2 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c289 (neg2 b19) (neg2 b23) (neg2 b31)
  have b59 : ¬ v 59 := u3x1 h.g3.c463 (neg2 b85) b32
  have b60 : ¬ v 60 := u3x1 h.g4.c546 (neg2 b95) b35
  exact u2x2 h.g2.c426 b59 b60

theorem d1703 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 85 ∨ ¬ v 19 ∨ ¬ v 2 ∨ ¬ v 76 ∨ ¬ v 90 ∨ ¬ v 23 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b33 : v 33 := u3x2 h.g3.c504 (neg2 b90) (neg2 b82)
  have b31 : v 31 := u3x2 h.g3.c454 (neg2 b76) (neg2 b82)
  have b32 : ¬ v 32 := u4x2 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c289 (neg2 b19) (neg2 b23) (neg2 b31)
  have b59 : ¬ v 59 := u3x1 h.g3.c463 (neg2 b85) b32
  have b60 : ¬ v 60 := u3x1 h.g4.c546 (neg2 b95) b35
  exact u2x2 h.g2.c426 b59 b60

theorem d1704 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 25 ∨ ¬ v 19 ∨ ¬ v 58 ∨ ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g5.c746 (neg2 b121) (neg2 b58)
  have b21 : v 21 := u3x2 h.g5.c745 (neg2 b121) (neg2 b56)
  exact u4x4 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25) (neg2 b27)

theorem d1705 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 62 ∨ ¬ v 58 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b27 : v 27 := u3x2 h.g5.c621 (neg2 b104) (neg2 b58)
  have b39 : v 39 := u3x2 h.g5.c622 (neg2 b104) (neg2 b62)
  exact u5x5 (d1669 v h) (neg2 b92) (neg2 b58) (neg2 b27) (neg2 b39) (neg2 b62)

theorem d1706 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 121 ∨ ¬ v 13 ∨ ¬ v 14 ∨ v 132 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 41 ∨ v 86 ∨ ¬ v 23 ∨ ¬ v 58 ∨ ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : v 2 := u4x0 (d956 v h) b86 (neg2 b77) (neg2 b49)
  have b1 : ¬ v 1 := u4x0 h.g0.c16 (neg2 b2) (neg2 b13) (neg2 b14)
  have b19 : v 19 := u6x0 (d1694 v h) b1 (neg2 b77) b132 (neg2 b49) (neg2 b56)
  have b37 : ¬ v 37 := u4x2 h.g2.c304 (neg2 b19) (neg2 b23) (neg2 b41)
  have b25 : ¬ v 25 := u5x1 (d1704 v h) (neg2 b121) (neg2 b19) (neg2 b58) (neg2 b56)
  have b98 : ¬ v 98 := u3x0 h.g4.c572 (neg2 b62) b37
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  exact u6x6 (d1154 v h) b1 (neg2 b49) b98 b115 b132 (neg2 b77)

theorem d1707 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 13 ∨ v 138 ∨ v 135 ∨ ¬ v 63 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 62 ∨ ¬ v 58 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : ¬ v 89 := u4x0 (d1674 v h) (neg2 b58) (neg2 b92) (neg2 b62)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b90 : ¬ v 90 := u11x2 (d1701 v h) (neg2 b74) (neg2 b13) b138 b135 (neg2 b63) (neg2 b53) (neg2 b51) (neg2 b62) (neg2 b58) (neg2 b92)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  exact u5x5 (d1676 v h) (neg2 b51) (neg2 b45) (neg2 b74) (neg2 b43) (neg2 b88)

theorem d1708 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 62 ∨ ¬ v 41 ∨ ¬ v 95 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b104 : ¬ v 104 := u4x0 (d1705 v h) (neg2 b62) (neg2 b58) (neg2 b92)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b64 : ¬ v 64 := u5x0 (d1690 v h) (neg2 b40) (neg2 b41) (neg2 b95) (neg2 b92)
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b54 : ¬ v 54 := u5x0 (d1686 v h) (neg2 b40) (neg2 b41) (neg2 b95) (neg2 b92)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b52 : ¬ v 52 := u5x0 (d1682 v h) (neg2 b41) (neg2 b95) (neg2 b40) (neg2 b92)
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b50 : ¬ v 50 := u5x0 (d1680 v h) (neg2 b41) (neg2 b95) (neg2 b40) (neg2 b92)
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b89 : ¬ v 89 := u4x0 (d1674 v h) (neg2 b58) (neg2 b92) (neg2 b62)
  have b86 : ¬ v 86 := u3x2 (d1610 v h) (neg2 b58) (neg2 b92)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b74 : ¬ v 74 := u10x0 (d1707 v h) (neg2 b13) b138 b135 (neg2 b63) (neg2 b53) (neg2 b51) (neg2 b62) (neg2 b58) (neg2 b92)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d956 v h) b86 (neg2 b77) (neg2 b49)
  have b121 : ¬ v 121 := u12x1 (d1706 v h) (neg2 b77) (neg2 b13) (neg2 b14) b132 (neg2 b49) (neg2 b62) (neg2 b41) b86 (neg2 b23) (neg2 b58) (neg2 b56)
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b5 : ¬ v 5 := u4x1 h.g0.c21 (neg2 b2) (neg2 b14) (neg2 b15)
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d1709 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 78 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 135 ∨ v 132 ∨ ¬ v 51 ∨ ¬ v 49 ∨ ¬ v 40 ∨ ¬ v 62 ∨ ¬ v 41 ∨ ¬ v 28 ∨ v 86 ∨ ¬ v 23 ∨ ¬ v 58 ∨ ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b2 : v 2 := u4x0 (d956 v h) b86 (neg2 b77) (neg2 b49)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : v 19 := u6x0 (d1694 v h) b1 (neg2 b77) b132 (neg2 b49) (neg2 b56)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b37 : ¬ v 37 := u4x2 h.g2.c304 (neg2 b19) (neg2 b23) (neg2 b41)
  have b26 : v 26 := u8x0 (d1671 v h) b102 b119 b136 (neg2 b58) b4 (neg2 b51) b135
  have b98 : ¬ v 98 := u3x0 h.g4.c572 (neg2 b62) b37
  have b38 : ¬ v 38 := u4x2 h.g2.c352 (neg2 b26) (neg2 b28) (neg2 b40)
  have b115 : v 115 := u6x3 (d1154 v h) b1 (neg2 b49) b98 b132 (neg2 b77)
  have b101 : ¬ v 101 := u3x0 h.g4.c597 (neg2 b62) b38
  have b25 : v 25 := u3x2 h.g5.c696 (neg2 b115) (neg2 b58)
  have b118 : v 118 := u8x4 (d1134 v h) b4 b119 b136 b102 b101 b135 (neg2 b51)
  have b20 : ¬ v 20 := u4x1 h.g1.c271 (neg2 b19) (neg2 b25) (neg2 b26)
  exact u3x3 h.g5.c720 (neg2 b118) (neg2 b56) b20

theorem d1710 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 41 ∨ ¬ v 95 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b86 : ¬ v 86 := u3x2 (d1610 v h) (neg2 b58) (neg2 b92)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b89 : ¬ v 89 := u4x0 (d1674 v h) (neg2 b58) (neg2 b92) (neg2 b62)
  have b50 : ¬ v 50 := u5x0 (d1680 v h) (neg2 b41) (neg2 b95) (neg2 b40) (neg2 b92)
  have b52 : ¬ v 52 := u5x0 (d1682 v h) (neg2 b41) (neg2 b95) (neg2 b40) (neg2 b92)
  have b54 : ¬ v 54 := u5x0 (d1686 v h) (neg2 b40) (neg2 b41) (neg2 b95) (neg2 b92)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b64 : ¬ v 64 := u5x0 (d1690 v h) (neg2 b40) (neg2 b41) (neg2 b95) (neg2 b92)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b79 : ¬ v 79 := u5x0 (d1708 v h) (neg2 b62) (neg2 b41) (neg2 b95) (neg2 b92)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b85 : ¬ v 85 := u4x1 (d1696 v h) (neg2 b88) (neg2 b63) (neg2 b49)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b76 : ¬ v 76 := u16x0 (d1709 v h) (neg2 b78) (neg2 b6) (neg2 b5) b135 b132 (neg2 b51) (neg2 b49) (neg2 b40) (neg2 b62) (neg2 b41) (neg2 b28) b86 (neg2 b23) (neg2 b58) (neg2 b56)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  exact u10x10 (d1707 v h) (neg2 b74) (neg2 b13) b138 b135 (neg2 b63) (neg2 b53) (neg2 b51) (neg2 b62) (neg2 b58) (neg2 b92)

theorem d1711 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 3 ∨ ¬ v 51 ∨ ¬ v 37 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u4x4 h.g1.c167 (neg2 b3) (neg2 b6) (neg2 b37) (neg2 b39)

theorem d1714 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 54 ∨ v 13 ∨ v 115 ∨ v 76 ∨ v 132 ∨ v 98 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b116 : v 116 := u9x7 (d1535 v h) b13 (neg2 b54) b76 b115 b98 b132 b1 (neg2 b79)
  exact u3x3 h.g5.c702 (neg2 b116) (neg2 b79) b13

theorem d1718 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 46 ∨ ¬ v 64 ∨ ¬ v 28 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g2.c370 (neg2 b27) (neg2 b28) (neg2 b45) (neg2 b46)

theorem d1723 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 34 ∨ ¬ v 60 ∨ ¬ v 46 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u4x4 h.g2.c403 (neg2 b34) (neg2 b35) (neg2 b46) (neg2 b47)

theorem d1726 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 61 ∨ ¬ v 94 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u3x2 h.g4.c539 (neg2 b94) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  exact u4x4 h.g1.c169 (neg2 b3) (neg2 b10) (neg2 b37) (neg2 b41)

theorem d1740 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 1 ∨ ¬ v 37 ∨ ¬ v 61 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u4x4 h.g0.c77 (neg2 b1) (neg2 b5) (neg2 b37) (neg2 b39)

theorem d1741 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 52 ∨ ¬ v 8 ∨ ¬ v 46 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g1.c190 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d1743 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 94 ∨ ¬ v 78 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b96 : ¬ v 96 := u3x0 h.g4.c551 (neg2 b78) b10
  have b95 : ¬ v 95 := u3x0 h.g4.c543 (neg2 b52) b10
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d1744 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 19 ∨ ¬ v 13 ∨ ¬ v 80 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  exact u4x4 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19) (neg2 b20)

theorem d1745 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 86 ∨ ¬ v 53 ∨ ¬ v 95 ∨ ¬ v 10 ∨ v 139 ∨ v 105 ∨ v 15 ∨ ¬ v 21 ∨ ¬ v 80 ∨ v 122 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  have b45 : ¬ v 45 := u4x2 h.g1.c191 (neg2 b6) (neg2 b10) (neg2 b47)
  have b121 : ¬ v 121 := u3x0 h.g6.c748 (neg2 b64) b45
  have b104 : ¬ v 104 := u3x0 h.g5.c623 (neg2 b64) b45
  have b138 : v 138 := u8x7 (d1277 v h) b15 (neg2 b53) b122 b105 b121 b104 b139
  have b27 : v 27 := u3x2 h.g6.c871 (neg2 b138) (neg2 b58)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b4 : ¬ v 4 := u4x0 h.g1.c188 (neg2 b10) (neg2 b44) (neg2 b47)
  have b20 : ¬ v 20 := u4x0 h.g1.c276 (neg2 b21) (neg2 b26) (neg2 b27)
  exact u4x4 (d1483 v h) b20 (neg2 b80) (neg2 b86) b4

theorem d1747 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 138 ∨ ¬ v 4 ∨ ¬ v 86 ∨ v 139 ∨ v 105 ∨ v 122 ∨ v 15 ∨ ¬ v 6 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b27 : ¬ v 27 := u4x3 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26)
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  exact u8x8 (d1277 v h) b15 (neg2 b53) b122 b105 b121 b104 b139 b138

theorem d1748 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 74 ∨ ¬ v 8 ∨ ¬ v 78 ∨ ¬ v 53 ∨ ¬ v 16 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b3 : ¬ v 3 := u4x0 h.g0.c108 (neg2 b8) (neg2 b13) (neg2 b16)
  exact u3x3 h.g3.c450 (neg2 b76) (neg2 b78) b3

theorem d1751 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 23 ∨ ¬ v 55 ∨ ¬ v 21 ∨ ¬ v 4 ∨ ¬ v 86 ∨ ¬ v 53 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b17 : ¬ v 17 := u4x1 h.g1.c199 (neg2 b13) (neg2 b19) (neg2 b23)
  have b94 : ¬ v 94 := u3x0 h.g4.c536 (neg2 b53) b17
  have b96 : ¬ v 96 := u3x0 h.g4.c552 (neg2 b79) b17
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b60 : ¬ v 60 := u4x3 (d1364 v h) (neg2 b95) (neg2 b4) (neg2 b86)
  have b6 : ¬ v 6 := u4x0 h.g0.c131 (neg2 b10) (neg2 b21) (neg2 b23)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  exact u6x6 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138 b104

theorem d1758 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 17 ∨ v 74 ∨ ¬ v 23 ∨ ¬ v 80 ∨ ¬ v 53 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b19 : ¬ v 19 := u4x2 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b23)
  exact u3x3 h.g3.c452 (neg2 b76) (neg2 b80) b19

theorem d1759 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 44 ∨ ¬ v 64 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  exact u4x4 h.g1.c181 (neg2 b3) (neg2 b4) (neg2 b43) (neg2 b44)

theorem d1760 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 75 ∨ ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 21 ∨ ¬ v 80 ∨ ¬ v 86 ∨ ¬ v 53 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g0.c131 (neg2 b6) (neg2 b21) (neg2 b23)
  have b74 : ¬ v 74 := u8x0 (d1751 v h) (neg2 b23) (neg2 b55) (neg2 b21) (neg2 b4) (neg2 b86) (neg2 b53) (neg2 b79)
  have b95 : ¬ v 95 := u3x0 h.g4.c543 (neg2 b52) b10
  have b17 : ¬ v 17 := u7x1 (d1758 v h) b75 b74 (neg2 b23) (neg2 b80) (neg2 b53) (neg2 b79)
  have b94 : ¬ v 94 := u3x0 h.g4.c536 (neg2 b53) b17
  have b96 : ¬ v 96 := u3x0 h.g4.c552 (neg2 b79) b17
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d1762 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 94 ∨ ¬ v 138 ∨ ¬ v 80 ∨ ¬ v 86 ∨ ¬ v 53 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b64 : v 64 := u2x1 h.g6.c866 (neg2 b138)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b6 : v 6 := u3x2 h.g6.c868 (neg2 b138) (neg2 b52)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b4 : ¬ v 4 := u4x0 h.g0.c126 (neg2 b6) (neg2 b20) (neg2 b21)
  have b75 : ¬ v 75 := u5x0 (d1447 v h) (neg2 b20) (neg2 b56) (neg2 b44) (neg2 b64)
  have b45 : ¬ v 45 := u4x3 h.g2.c321 (neg2 b20) (neg2 b21) (neg2 b44)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b84 : ¬ v 84 := u3x1 h.g3.c506 (neg2 b90) b45
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b43 : ¬ v 43 := u4x2 h.g1.c256 (neg2 b13) (neg2 b14) (neg2 b44)
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b1 : v 1 := u8x5 (d1635 v h) b43 b133 b99 b116 b132 (neg2 b64) (neg2 b49)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u4x4 h.g0.c19 (neg2 b1) (neg2 b9) (neg2 b13) (neg2 b17)

theorem d1763 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 23 ∨ ¬ v 17 ∨ ¬ v 80 ∨ ¬ v 86 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  exact u4x4 h.g1.c203 (neg2 b14) (neg2 b17) (neg2 b20) (neg2 b23)

theorem d1764 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 138 ∨ ¬ v 80 ∨ ¬ v 86 ∨ ¬ v 53 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u2x1 h.g6.c866 (neg2 b138)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b6 : v 6 := u3x2 h.g6.c868 (neg2 b138) (neg2 b52)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b56 : ¬ v 56 := u7x0 (d1762 v h) (neg2 b94) (neg2 b138) (neg2 b80) (neg2 b86) (neg2 b53) (neg2 b90)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b4 : v 4 := u6x0 (d1763 v h) (neg2 b23) (neg2 b17) (neg2 b80) (neg2 b86) (neg2 b79)
  have b75 : ¬ v 75 := u5x0 (d1759 v h) (neg2 b4) (neg2 b44) (neg2 b64) (neg2 b52)
  exact u9x9 (d1760 v h) (neg2 b23) b75 (neg2 b4) (neg2 b6) (neg2 b21) (neg2 b80) (neg2 b86) (neg2 b53) (neg2 b79)

theorem d1765 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 138 ∨ ¬ v 21 ∨ ¬ v 80 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : v 64 := u2x1 h.g6.c866 (neg2 b138)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b27 : v 27 := u3x2 h.g6.c871 (neg2 b138) (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g1.c188 (neg2 b10) (neg2 b44) (neg2 b47)
  have b20 : ¬ v 20 := u4x0 h.g1.c276 (neg2 b21) (neg2 b26) (neg2 b27)
  exact u4x4 (d1483 v h) b20 (neg2 b80) (neg2 b86) b4

theorem d1766 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 80 ∨ ¬ v 86 ∨ ¬ v 53 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b64 : v 64 := u2x1 h.g6.c866 (neg2 b138)
  have b6 : v 6 := u3x2 h.g6.c868 (neg2 b138) (neg2 b52)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b94 : ¬ v 94 := u6x0 (d1764 v h) (neg2 b138) (neg2 b80) (neg2 b86) (neg2 b53) (neg2 b90)
  have b95 : ¬ v 95 := u5x0 (d1765 v h) (neg2 b138) (neg2 b21) (neg2 b80) (neg2 b86)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b23 : v 23 := u3x2 h.g4.c553 (neg2 b96) (neg2 b80)
  have b4 : v 4 := u6x0 (d1763 v h) (neg2 b23) (neg2 b17) (neg2 b80) (neg2 b86) (neg2 b79)
  have b75 : ¬ v 75 := u5x0 (d1759 v h) (neg2 b4) (neg2 b44) (neg2 b64) (neg2 b52)
  exact u9x9 (d1760 v h) (neg2 b23) b75 (neg2 b4) (neg2 b6) (neg2 b21) (neg2 b80) (neg2 b86) (neg2 b53) (neg2 b79)

theorem d1767 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 96 ∨ v 75 ∨ v 138 ∨ ¬ v 4 ∨ ¬ v 21 ∨ ¬ v 80 ∨ ¬ v 86 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b23 : v 23 := u3x2 h.g4.c553 (neg2 b96) (neg2 b80)
  have b15 : ¬ v 15 := u4x0 h.g1.c206 (neg2 b17) (neg2 b21) (neg2 b23)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b6 : ¬ v 6 := u9x3 (d1760 v h) (neg2 b23) b75 (neg2 b4) (neg2 b21) (neg2 b80) (neg2 b86) (neg2 b53) (neg2 b79)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d1768 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 1 ∨ ¬ v 79 ∨ ¬ v 54 ∨ v 76 ∨ v 132 ∨ v 98 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b115 : v 115 := u8x3 (d1714 v h) (neg2 b79) (neg2 b54) b13 b76 b132 b98 b1
  exact u3x3 h.g5.c694 (neg2 b115) (neg2 b54) b13

theorem d1769 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 120 ∨ ¬ v 55 ∨ v 98 ∨ ¬ v 54 ∨ v 15 ∨ ¬ v 23 ∨ ¬ v 17 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b5 : v 5 := u3x2 h.g5.c734 (neg2 b120) (neg2 b49)
  have b13 : ¬ v 13 := u4x0 h.g1.c199 (neg2 b17) (neg2 b19) (neg2 b23)
  have b1 : ¬ v 1 := u9x2 (d1555 v h) (neg2 b55) (neg2 b74) b105 b122 b139 b15 (neg2 b54) (neg2 b5)
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  exact u7x7 (d1768 v h) b13 b1 (neg2 b79) (neg2 b54) b76 b132 b98

theorem d1770 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 27 ∨ ¬ v 81 ∨ ¬ v 21 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b25 : ¬ v 25 := u4x2 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b27)
  exact u3x3 h.g3.c453 (neg2 b76) (neg2 b81) b25

theorem d1771 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 75 ∨ v 138 ∨ ¬ v 4 ∨ ¬ v 80 ∨ ¬ v 86 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b23 : v 23 := u3x2 h.g4.c553 (neg2 b96) (neg2 b80)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b15 : ¬ v 15 := u4x0 h.g1.c206 (neg2 b17) (neg2 b21) (neg2 b23)
  have b53 : ¬ v 53 := u9x0 (d1767 v h) (neg2 b96) b75 b138 (neg2 b4) (neg2 b21) (neg2 b80) (neg2 b86) (neg2 b79)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b20 : ¬ v 20 := u4x2 h.g1.c203 (neg2 b14) (neg2 b17) (neg2 b23)
  have b98 : ¬ v 98 := u5x0 (d1256 v h) (neg2 b14) (neg2 b54) (neg2 b4) (neg2 b52)
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b76 : ¬ v 76 := u5x0 (d1770 v h) (neg2 b27) (neg2 b81) (neg2 b21) (neg2 b80)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b120 : ¬ v 120 := u9x1 (d1769 v h) (neg2 b74) (neg2 b55) b98 (neg2 b54) b15 (neg2 b23) (neg2 b17) (neg2 b79)
  have b13 : ¬ v 13 := u4x0 h.g1.c199 (neg2 b17) (neg2 b19) (neg2 b23)
  have b25 : ¬ v 25 := u4x2 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b27)
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b1 : v 1 := u7x1 (d1768 v h) b13 (neg2 b79) (neg2 b54) b76 b132 b98
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b5 : ¬ v 5 := u4x1 h.g0.c32 (neg2 b1) (neg2 b19) (neg2 b21)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b6 : v 6 := u10x7 (d1666 v h) (neg2 b90) b120 b103 (neg2 b1) (neg2 b58) b15 (neg2 b27) b138 (neg2 b74)
  exact u10x10 (d1660 v h) (neg2 b6) (neg2 b54) (neg2 b14) (neg2 b27) (neg2 b79) (neg2 b4) (neg2 b1) (neg2 b86) b138 (neg2 b74)

theorem d1772 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 138 ∨ ¬ v 4 ∨ v 94 ∨ ¬ v 80 ∨ ¬ v 86 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b75 : ¬ v 75 := u5x0 (d1759 v h) (neg2 b4) (neg2 b44) (neg2 b64) (neg2 b52)
  have b96 : ¬ v 96 := u7x0 (d1771 v h) b75 b138 (neg2 b4) (neg2 b80) (neg2 b86) (neg2 b90)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g1.c188 (neg2 b4) (neg2 b10) (neg2 b44) (neg2 b47)

theorem d1773 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 10 ∨ ¬ v 95 ∨ ¬ v 86 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b41 : v 41 := u3x2 h.g4.c547 (neg2 b95) (neg2 b62)
  exact u4x4 h.g1.c173 (neg2 b4) (neg2 b10) (neg2 b38) (neg2 b41)

theorem d1774 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 100 ∨ v 134 ∨ v 117 ∨ v 118 ∨ v 101 ∨ v 135 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inl z))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u3x0 h.g6.c853 (neg2 b80) b20
  have b102 : ¬ v 102 := u3x0 h.g4.c603 (neg2 b80) b20
  have b119 : ¬ v 119 := u3x0 h.g5.c728 (neg2 b80) b20
  have b70 : ¬ v 70 := u4x0 h.g6.c832 b134 b135 b136
  have b68 : ¬ v 68 := u4x0 h.g4.c582 b100 b101 b102
  have b69 : ¬ v 69 := u4x0 h.g5.c707 b117 b118 b119
  exact u3x3 h.g2.c430 b68 b69 b70

theorem d1777 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 86 ∨ ¬ v 77 ∨ ¬ v 20 ∨ v 98 ∨ ¬ v 19 ∨ v 132 ∨ ¬ v 80 ∨ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b5) (neg2 b19) (neg2 b21)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b20) (neg2 b21)
  have b49 : ¬ v 49 := u6x1 (d1154 v h) b1 b98 b115 b132 (neg2 b77)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  exact u2x2 h.g2.c421 b49 b50

theorem d1780 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 94 ∨ ¬ v 56 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b96 : ¬ v 96 := u3x0 h.g4.c553 (neg2 b80) b23
  have b95 : ¬ v 95 := u3x0 h.g4.c545 (neg2 b56) b23
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d1786 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 76 ∨ v 115 ∨ v 98 ∨ v 1 ∨ v 86 ∨ v 132 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : ¬ v 51 := u7x1 (d1158 v h) b3 b98 b115 b1 b132 (neg2 b77)
  have b78 : ¬ v 78 := u3x1 h.g3.c450 (neg2 b76) b3
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d1790 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 51 ∨ ¬ v 54 ∨ ¬ v 78 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c719 (neg2 b54) b14
  have b135 : ¬ v 135 := u3x0 h.g6.c844 (neg2 b54) b14
  have b101 : ¬ v 101 := u3x0 h.g4.c594 (neg2 b54) b14
  exact u7x7 (d1683 v h) b4 b119 b101 b118 b135 (neg2 b78) (neg2 b51)

theorem d1796 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 51 ∨ v 38 ∨ ¬ v 37 ∨ v 44 ∨ ¬ v 43 ∨ v 4 ∨ v 102 ∨ v 136 ∨ v 119 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : ¬ v 61 := u5x4 (d1711 v h) (neg2 b88) (neg2 b3) (neg2 b51) (neg2 b37)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b45 : ¬ v 45 := u4x3 h.g1.c182 (neg2 b3) (neg2 b6) (neg2 b43)
  have b135 : ¬ v 135 := u3x0 h.g6.c848 (neg2 b62) b38
  have b101 : ¬ v 101 := u3x0 h.g4.c597 (neg2 b62) b38
  have b63 : ¬ v 63 := u3x1 h.g3.c490 (neg2 b88) b45
  have b118 : v 118 := u8x4 (d1134 v h) b4 b119 b136 b102 b101 b135 (neg2 b51)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  exact u3x3 h.g5.c723 (neg2 b118) (neg2 b64) b44

theorem d1797 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 76 ∨ ¬ v 87 ∨ ¬ v 19 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  exact u4x4 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19) (neg2 b20)

theorem d1800 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 63 ∨ ¬ v 43 ∨ ¬ v 55 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  exact u4x4 h.g2.c319 (neg2 b19) (neg2 b23) (neg2 b43) (neg2 b47)

theorem d1802 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 23 ∨ ¬ v 94 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 86 ∨ v 4 ∨ ¬ v 19 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b59 : v 59 := u2x1 h.g4.c558 (neg2 b97)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b25 : v 25 := u3x2 h.g4.c563 (neg2 b97) (neg2 b57)
  have b32 : ¬ v 32 := u4x2 h.g2.c293 (neg2 b20) (neg2 b23) (neg2 b35)
  have b26 : ¬ v 26 := u4x3 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25)
  have b134 : ¬ v 134 := u3x0 h.g6.c839 (neg2 b59) b32
  exact u8x8 (d1497 v h) b26 b135 b101 b118 b4 b86 b134 (neg2 b57)

theorem d1803 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 57 ∨ v 135 ∨ v 118 ∨ v 4 ∨ v 101 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b134 : v 134 := u8x6 (d1497 v h) b26 b135 b101 b118 b4 b86 (neg2 b57)
  exact u3x3 h.g6.c838 (neg2 b134) (neg2 b57) b26

theorem d1805 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 135 ∨ v 101 ∨ v 118 ∨ v 4 ∨ v 134 ∨ v 117 ∨ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b51 : ¬ v 51 := u7x6 (d1683 v h) b4 b119 b101 b118 b135 (neg2 b78)
  have b52 : ¬ v 52 := u8x1 (d1218 v h) b4 b117 b100 b134 b119 b136 b102
  exact u2x2 h.g2.c422 b51 b52

theorem d1806 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 74 ∨ ¬ v 86 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b77 : ¬ v 77 := u4x2 (d1293 v h) b2 b4 (neg2 b86)
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d1807 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 15 ∨ ¬ v 88 ∨ ¬ v 17 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g1.c266 (neg2 b15) (neg2 b17) (neg2 b45) (neg2 b47)

theorem d1808 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 75 ∨ ¬ v 56 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  exact u5x5 (d1447 v h) (neg2 b75) (neg2 b20) (neg2 b56) (neg2 b44) (neg2 b64)

theorem d1810 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 45 ∨ ¬ v 88 ∨ ¬ v 47 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b41 : v 41 := u3x2 h.g4.c539 (neg2 b94) (neg2 b61)
  exact u4x4 h.g2.c416 (neg2 b39) (neg2 b41) (neg2 b45) (neg2 b47)

theorem d1811 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  exact u4x4 h.g2.c301 (neg2 b19) (neg2 b20) (neg2 b37) (neg2 b38)

theorem d1812 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 94 ∨ ¬ v 61 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  exact u5x5 (d1810 v h) (neg2 b61) (neg2 b45) (neg2 b88) (neg2 b47) (neg2 b94)

theorem d1813 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 19 ∨ ¬ v 56 ∨ ¬ v 3 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g5.c618 (neg2 b104) (neg2 b52)
  have b21 : v 21 := u3x2 h.g5.c620 (neg2 b104) (neg2 b56)
  exact u4x4 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19) (neg2 b21)

theorem d1814 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 19 ∨ ¬ v 56 ∨ ¬ v 3 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  exact u4x4 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19) (neg2 b21)

theorem d1815 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 53 ∨ v 4 ∨ ¬ v 19 ∨ ¬ v 50 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b2) (neg2 b19) (neg2 b20)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b116 : ¬ v 116 := u3x0 h.g5.c702 (neg2 b79) b13
  exact u8x8 (d1532 v h) b13 b114 b99 b133 b116 b1 (neg2 b53) (neg2 b50)

theorem d1816 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 56 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b2) (neg2 b19) (neg2 b20)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b4 : ¬ v 4 := u4x1 h.g0.c121 (neg2 b3) (neg2 b19) (neg2 b20)
  have b26 : v 26 := u4x0 (d1465 v h) (neg2 b81) (neg2 b86) b4
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b58 : ¬ v 58 := u5x2 (d1594 v h) (neg2 b75) (neg2 b26) (neg2 b20) (neg2 b56)
  have b133 : ¬ v 133 := u3x0 h.g6.c829 (neg2 b81) b25
  have b99 : ¬ v 99 := u3x0 h.g4.c579 (neg2 b81) b25
  have b116 : ¬ v 116 := u3x0 h.g5.c704 (neg2 b81) b25
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  exact u8x8 (d1417 v h) b1 b99 b133 b131 b116 (neg2 b50) b97 b114

theorem d1817 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b95 : ¬ v 95 := u5x0 (d1525 v h) (neg2 b2) (neg2 b56) (neg2 b50) (neg2 b20)
  have b4 : ¬ v 4 := u4x1 h.g0.c121 (neg2 b3) (neg2 b19) (neg2 b20)
  have b62 : ¬ v 62 := u5x0 (d1811 v h) (neg2 b19) (neg2 b75) (neg2 b86) (neg2 b20)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b89 : ¬ v 89 := u5x0 (d1814 v h) (neg2 b19) (neg2 b56) (neg2 b3) (neg2 b52)
  have b81 : ¬ v 81 := u5x0 (d1816 v h) (neg2 b56) (neg2 b75) (neg2 b86) (neg2 b20)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b88 : ¬ v 88 := u4x0 (d1812 v h) (neg2 b94) (neg2 b61) (neg2 b63)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b53 : ¬ v 53 := u7x1 (d1815 v h) (neg2 b79) b4 (neg2 b19) (neg2 b50) (neg2 b86) (neg2 b20)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  exact u3x3 h.g2.c443 (neg2 b75) (neg2 b54) b13

theorem d1818 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b4 : ¬ v 4 := u4x1 h.g0.c121 (neg2 b3) (neg2 b19) (neg2 b20)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b53 : ¬ v 53 := u7x1 (d1815 v h) (neg2 b79) b4 (neg2 b19) (neg2 b50) (neg2 b86) (neg2 b20)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  exact u3x3 h.g2.c443 (neg2 b75) (neg2 b54) b13

theorem d1819 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  exact u4x4 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19) (neg2 b20)

theorem d1820 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  exact u4x4 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d1821 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b56 : ¬ v 56 := u5x0 (d1817 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b4 : ¬ v 4 := u4x1 h.g0.c121 (neg2 b3) (neg2 b19) (neg2 b20)
  have b62 : ¬ v 62 := u5x0 (d1811 v h) (neg2 b19) (neg2 b75) (neg2 b86) (neg2 b20)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b79 : ¬ v 79 := u5x0 (d1818 v h) (neg2 b19) (neg2 b75) (neg2 b86) (neg2 b20)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b54 : ¬ v 54 := u5x0 (d1819 v h) (neg2 b19) (neg2 b75) (neg2 b86) (neg2 b20)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b94 : ¬ v 94 := u4x1 (d1812 v h) (neg2 b88) (neg2 b61) (neg2 b63)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b58 : ¬ v 58 := u5x0 (d1820 v h) (neg2 b19) (neg2 b75) (neg2 b86) (neg2 b20)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b26 : ¬ v 26 := u4x2 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b27)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  exact u4x4 (d1465 v h) b26 (neg2 b81) (neg2 b86) b4

theorem d1822 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 54 ∨ v 26 ∨ v 95 ∨ ¬ v 55 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b81 : ¬ v 81 := u4x1 (d1465 v h) b26 (neg2 b86) b4
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b14 : ¬ v 14 := u4x0 h.g1.c203 (neg2 b17) (neg2 b20) (neg2 b23)
  have b79 : ¬ v 79 := u4x2 (d1298 v h) b14 b4 (neg2 b86)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  exact u4x4 h.g2.c326 (neg2 b21) (neg2 b23) (neg2 b45) (neg2 b47)

theorem d1823 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 46 ∨ ¬ v 34 ∨ ¬ v 59 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g2.c403 (neg2 b34) (neg2 b35) (neg2 b46) (neg2 b47)

theorem d1824 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 26 ∨ v 95 ∨ ¬ v 75 ∨ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u3x1 h.g3.c470 (neg2 b86) b26
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b56 : ¬ v 56 := u5x0 (d1817 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b19 : ¬ v 19 := u5x0 (d1821 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b4 : v 4 := u8x0 (d1822 v h) b54 b26 b95 (neg2 b55) (neg2 b86) (neg2 b20) (neg2 b63)
  have b60 : ¬ v 60 := u4x3 (d1263 v h) (neg2 b75) (neg2 b4) (neg2 b86)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b80 : ¬ v 80 := u7x6 (d1318 v h) b19 b97 b131 b114 b1 b74
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b88 : ¬ v 88 := u4x2 (d1399 v h) (neg2 b63) (neg2 b57) (neg2 b91)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b94 : ¬ v 94 := u5x0 (d1823 v h) (neg2 b46) (neg2 b34) (neg2 b59) (neg2 b63)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b35 : ¬ v 35 := u4x3 h.g1.c238 (neg2 b16) (neg2 b17) (neg2 b34)
  have b47 : ¬ v 47 := u4x3 h.g1.c268 (neg2 b16) (neg2 b17) (neg2 b46)
  have b82 : ¬ v 82 := u3x1 h.g4.c554 (neg2 b96) b35
  have b84 : ¬ v 84 := u3x1 h.g4.c556 (neg2 b96) b47
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b116 : v 116 := u8x4 (d1417 v h) b1 b99 b133 b131 (neg2 b50) b97 b114
  have b25 : v 25 := u3x2 h.g5.c704 (neg2 b116) (neg2 b81)
  have b13 : v 13 := u3x2 h.g5.c702 (neg2 b116) (neg2 b79)
  exact u4x4 h.g1.c213 (neg2 b13) (neg2 b16) (neg2 b25) (neg2 b28)

theorem d1825 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 94 ∨ ¬ v 91 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u5x5 (d1823 v h) (neg2 b94) (neg2 b46) (neg2 b34) (neg2 b59) (neg2 b63)

theorem d1826 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 95 ∨ ¬ v 75 ∨ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b56 : ¬ v 56 := u5x0 (d1817 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b19 : ¬ v 19 := u5x0 (d1821 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b54 : v 54 := u8x0 (d1824 v h) b26 b95 (neg2 b75) b74 (neg2 b86) (neg2 b20) (neg2 b63)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b1 : ¬ v 1 := u4x0 h.g0.c16 (neg2 b2) (neg2 b13) (neg2 b14)
  have b4 : ¬ v 4 := u5x4 (d1653 v h) (neg2 b75) (neg2 b14) (neg2 b52) (neg2 b54)
  have b80 : ¬ v 80 := u7x6 (d1318 v h) b19 b97 b131 b114 b1 b74
  have b81 : ¬ v 81 := u4x1 (d1465 v h) b26 (neg2 b86) b4
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b59 : ¬ v 59 := u4x0 (d1825 v h) (neg2 b94) (neg2 b91) (neg2 b63)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  exact u5x5 (d1245 v h) (neg2 b75) (neg2 b14) (neg2 b54) (neg2 b32) (neg2 b60)

theorem d1827 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 94 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b59 : ¬ v 59 := u4x0 (d1825 v h) (neg2 b94) (neg2 b91) (neg2 b63)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b62 : ¬ v 62 := u5x0 (d1326 v h) (neg2 b75) (neg2 b31) (neg2 b32) (neg2 b86)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b41 : v 41 := u3x2 h.g4.c539 (neg2 b94) (neg2 b61)
  exact u5x5 (d1149 v h) (neg2 b91) (neg2 b63) (neg2 b47) (neg2 b41) (neg2 b61)

theorem d1828 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 1 ∨ ¬ v 75 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  exact u4x4 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b31) (neg2 b32)

theorem d1829 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 75 ∨ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : ¬ v 56 := u5x0 (d1817 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b19 : ¬ v 19 := u5x0 (d1821 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b44 : ¬ v 44 := u4x2 h.g2.c323 (neg2 b20) (neg2 b23) (neg2 b47)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b91 : ¬ v 91 := u5x0 (d1827 v h) (neg2 b94) (neg2 b75) (neg2 b86) (neg2 b63)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b1 : v 1 := u7x4 (d1318 v h) b19 b97 b131 b114 b74 (neg2 b80)
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b60 : ¬ v 60 := u4x0 (d1828 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b66 : v 66 := u3x1 h.g2.c429 b65 b67
  have b115 : v 115 := u4x2 h.g5.c682 (neg2 b66) b114 b116
  have b62 : v 62 := u2x1 h.g5.c691 (neg2 b115)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  exact u4x4 h.g0.c76 (neg2 b1) (neg2 b2) (neg2 b37) (neg2 b38)

theorem d1830 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 1 ∨ ¬ v 75 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  exact u4x4 h.g0.c76 (neg2 b1) (neg2 b2) (neg2 b37) (neg2 b38)

theorem d1831 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 98 ∨ ¬ v 81 ∨ ¬ v 26 ∨ v 114 ∨ v 97 ∨ v 131 ∨ ¬ v 75 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b133 : ¬ v 133 := u3x0 h.g6.c829 (neg2 b81) b25
  have b99 : ¬ v 99 := u3x0 h.g4.c579 (neg2 b81) b25
  have b116 : ¬ v 116 := u3x0 h.g5.c704 (neg2 b81) b25
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b62 : ¬ v 62 := u4x0 (d1830 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b115 : ¬ v 115 := u2x0 h.g5.c691 b62
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b67 : v 67 := u3x2 h.g2.c429 b65 b66
  have b132 : v 132 := u4x2 h.g6.c807 (neg2 b67) b131 b133
  have b64 : v 64 := u2x1 h.g6.c816 (neg2 b132)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  exact u4x4 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d1832 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 75 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  exact u4x4 h.g2.c361 (neg2 b25) (neg2 b26) (neg2 b43) (neg2 b44)

theorem d1833 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 75 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  exact u4x4 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25) (neg2 b26)

theorem d1834 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 40 ∨ ¬ v 61 ∨ ¬ v 46 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u4x4 h.g2.c415 (neg2 b39) (neg2 b40) (neg2 b45) (neg2 b46)

theorem d1835 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ v 88 ∨ ¬ v 91 ∨ ¬ v 96 ∨ ¬ v 26 ∨ v 95 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b133 : v 133 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b84 : v 84 := u2x1 h.g6.c824 (neg2 b133)
  have b25 : v 25 := u3x2 h.g6.c829 (neg2 b133) (neg2 b81)
  have b47 : v 47 := u4x0 (d1142 v h) b95 (neg2 b63) (neg2 b84)
  have b54 : ¬ v 54 := u5x0 (d1833 v h) (neg2 b25) (neg2 b26) (neg2 b75) (neg2 b86)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b17 : ¬ v 17 := u4x1 h.g1.c268 (neg2 b16) (neg2 b46) (neg2 b47)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b96) b17
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  exact u2x2 h.g3.c499 (neg2 b90) b79

theorem d1836 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 88 ∨ ¬ v 34 ∨ ¬ v 91 ∨ ¬ v 96 ∨ ¬ v 26 ∨ ¬ v 75 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b82 : v 82 := u2x1 h.g4.c574 (neg2 b99)
  have b25 : v 25 := u3x2 h.g4.c579 (neg2 b99) (neg2 b81)
  have b35 : v 35 := u3x2 h.g4.c554 (neg2 b96) (neg2 b82)
  have b54 : ¬ v 54 := u5x0 (d1833 v h) (neg2 b25) (neg2 b26) (neg2 b75) (neg2 b86)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b17 : ¬ v 17 := u4x1 h.g1.c238 (neg2 b16) (neg2 b34) (neg2 b35)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  exact u3x3 h.g4.c552 (neg2 b96) (neg2 b79) b17

theorem d1837 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 34 ∨ ¬ v 91 ∨ v 1 ∨ ¬ v 96 ∨ ¬ v 26 ∨ v 95 ∨ v 114 ∨ v 97 ∨ v 131 ∨ ¬ v 75 ∨ ¬ v 86 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  have b88 : ¬ v 88 := u5x0 (d1834 v h) (neg2 b40) (neg2 b61) (neg2 b46) (neg2 b63)
  have b133 : ¬ v 133 := u9x0 (d1835 v h) b88 (neg2 b91) (neg2 b96) (neg2 b26) b95 (neg2 b75) (neg2 b86) (neg2 b63)
  have b99 : ¬ v 99 := u8x0 (d1836 v h) b88 (neg2 b34) (neg2 b91) (neg2 b96) (neg2 b26) (neg2 b75) (neg2 b86)
  have b116 : v 116 := u8x4 (d1417 v h) b1 b99 b133 b131 (neg2 b50) b97 b114
  have b83 : v 83 := u2x1 h.g5.c699 (neg2 b116)
  have b25 : v 25 := u3x2 h.g5.c704 (neg2 b116) (neg2 b81)
  have b41 : v 41 := u3x2 h.g4.c555 (neg2 b96) (neg2 b83)
  have b54 : ¬ v 54 := u5x0 (d1833 v h) (neg2 b25) (neg2 b26) (neg2 b75) (neg2 b86)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b17 : ¬ v 17 := u4x1 h.g1.c253 (neg2 b16) (neg2 b40) (neg2 b41)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  exact u3x3 h.g4.c552 (neg2 b96) (neg2 b79) b17

theorem d1838 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 96 ∨ ¬ v 26 ∨ v 95 ∨ v 114 ∨ v 97 ∨ v 131 ∨ v 19 ∨ v 92 ∨ ¬ v 75 ∨ v 74 ∨ ¬ v 86 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b1 : ¬ v 1 := u9x0 (d1831 v h) b98 (neg2 b81) (neg2 b26) b114 b97 b131 (neg2 b75) (neg2 b86)
  have b80 : ¬ v 80 := u7x6 (d1318 v h) b19 b97 b131 b114 b1 b74
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b61 : ¬ v 61 := u13x0 (d1837 v h) (neg2 b34) (neg2 b91) b1 (neg2 b96) (neg2 b26) b95 b114 b97 b131 (neg2 b75) (neg2 b86) (neg2 b63)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b25 : ¬ v 25 := u4x0 h.g2.c346 (neg2 b26) (neg2 b37) (neg2 b38)
  have b133 : ¬ v 133 := u3x0 h.g6.c829 (neg2 b81) b25
  have b99 : ¬ v 99 := u3x0 h.g4.c579 (neg2 b81) b25
  have b116 : ¬ v 116 := u3x0 h.g5.c704 (neg2 b81) b25
  exact u8x8 (d1417 v h) b1 b99 b133 b131 b116 (neg2 b50) b97 b114

theorem d1839 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 75 ∨ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : ¬ v 94 := u6x0 (d1829 v h) (neg2 b75) b74 (neg2 b86) (neg2 b20) (neg2 b63)
  have b56 : ¬ v 56 := u5x0 (d1817 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b19 : ¬ v 19 := u5x0 (d1821 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b26 : v 26 := u7x0 (d1826 v h) b95 (neg2 b75) b74 (neg2 b86) (neg2 b20) (neg2 b63)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b60 : v 60 := u13x0 (d1838 v h) (neg2 b96) (neg2 b26) b95 b114 b97 b131 b19 b92 (neg2 b75) b74 (neg2 b86) (neg2 b63)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b1 : ¬ v 1 := u4x1 (d1828 v h) (neg2 b60) (neg2 b75) (neg2 b86)
  have b25 : ¬ v 25 := u4x0 h.g2.c331 (neg2 b26) (neg2 b31) (neg2 b32)
  have b133 : ¬ v 133 := u3x0 h.g6.c829 (neg2 b81) b25
  have b99 : ¬ v 99 := u3x0 h.g4.c579 (neg2 b81) b25
  have b116 : ¬ v 116 := u3x0 h.g5.c704 (neg2 b81) b25
  exact u8x8 (d1417 v h) b1 b99 b133 b131 b116 (neg2 b50) b97 b114

theorem d1840 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 76 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b56 : ¬ v 56 := u5x0 (d1817 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b19 : ¬ v 19 := u5x0 (d1821 v h) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b95 : v 95 := u6x0 (d1839 v h) (neg2 b75) b74 (neg2 b86) (neg2 b20) (neg2 b63)
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b62 : ¬ v 62 := u4x2 (d1615 v h) (neg2 b75) (neg2 b86) (neg2 b58)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b9) (neg2 b10)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b54 : ¬ v 54 := u5x0 (d1833 v h) (neg2 b25) (neg2 b26) (neg2 b75) (neg2 b86)
  have b80 : ¬ v 80 := u7x6 (d1318 v h) b19 b97 b131 b114 b1 b74
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  have b88 : ¬ v 88 := u5x0 (d1834 v h) (neg2 b40) (neg2 b61) (neg2 b46) (neg2 b63)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b13 : ¬ v 13 := u4x0 h.g1.c211 (neg2 b14) (neg2 b25) (neg2 b26)
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b116 : ¬ v 116 := u3x0 h.g5.c702 (neg2 b79) b13
  exact u8x8 (d1532 v h) b13 b114 b99 b133 b116 b1 (neg2 b53) (neg2 b50)

theorem d1842 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 19 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b115 : ¬ v 115 := u3x0 h.g5.c695 (neg2 b56) b19
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b98 : ¬ v 98 := u3x0 h.g4.c570 (neg2 b56) b19
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b89 : ¬ v 89 := u5x0 (d1597 v h) (neg2 b26) (neg2 b58) (neg2 b20) (neg2 b56)
  have b4 : ¬ v 4 := u4x0 h.g0.c128 (neg2 b10) (neg2 b20) (neg2 b23)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b1 : v 1 := u8x0 (d1473 v h) b116 b99 b133 b132 b115 (neg2 b49) b98
  have b88 : ¬ v 88 := u4x1 (d1631 v h) (neg2 b63) (neg2 b1) (neg2 b74)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b17 : ¬ v 17 := u6x2 (d1763 v h) b4 (neg2 b23) (neg2 b80) (neg2 b86) (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g1.c201 (neg2 b14) (neg2 b20) (neg2 b21)
  have b6 : ¬ v 6 := u4x0 h.g0.c131 (neg2 b10) (neg2 b21) (neg2 b23)
  have b138 : ¬ v 138 := u5x1 (d1765 v h) (neg2 b95) (neg2 b21) (neg2 b80) (neg2 b86)
  have b54 : ¬ v 54 := u3x1 h.g4.c544 (neg2 b95) b17
  have b53 : ¬ v 53 := u7x0 (d1663 v h) (neg2 b90) (neg2 b1) b15 b6 b138 (neg2 b74)
  exact u2x2 h.g2.c423 b53 b54

theorem d1843 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 26 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  exact u4x4 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d1844 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 81 ∨ ¬ v 26 ∨ ¬ v 56 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b15 : ¬ v 15 := u4x1 h.g1.c201 (neg2 b14) (neg2 b20) (neg2 b21)
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  exact u5x5 (d1648 v h) b27 b15 (neg2 b89) (neg2 b81) (neg2 b54)

theorem d1845 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 26 ∨ v 19 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b95 : ¬ v 95 := u6x0 (d1842 v h) b19 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b88 : ¬ v 88 := u4x1 (d1631 v h) (neg2 b63) (neg2 b1) (neg2 b74)
  have b94 : ¬ v 94 := u5x0 (d1656 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b89 : ¬ v 89 := u6x0 (d1844 v h) (neg2 b81) (neg2 b26) (neg2 b56) (neg2 b86) (neg2 b20)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b80 : ¬ v 80 := u5x1 (d1843 v h) (neg2 b90) (neg2 b81) (neg2 b26) (neg2 b20)
  have b21 : ¬ v 21 := u4x1 h.g1.c276 (neg2 b20) (neg2 b26) (neg2 b27)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b25 : ¬ v 25 := u9x0 (d1661 v h) b121 b104 (neg2 b90) (neg2 b96) (neg2 b1) (neg2 b43) b138 (neg2 b49)
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  exact u2x2 h.g2.c425 b57 b58

theorem d1846 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 1 ∨ ¬ v 26 ∨ v 132 ∨ v 98 ∨ v 76 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b13 : v 13 := u7x0 (d1768 v h) b1 (neg2 b79) (neg2 b54) b76 b132 b98
  exact u4x4 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25) (neg2 b26)

theorem d1847 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 31 ∨ ¬ v 59 ∨ ¬ v 43 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g2.c394 (neg2 b31) (neg2 b35) (neg2 b43) (neg2 b47)

theorem d1848 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 135 ∨ v 117 ∨ v 100 ∨ v 1 ∨ ¬ v 26 ∨ v 19 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b80 : ¬ v 80 := u6x2 (d1305 v h) b19 b97 b131 b114 (neg2 b74)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b98 : ¬ v 98 := u3x0 h.g4.c570 (neg2 b56) b19
  have b54 : ¬ v 54 := u9x0 (d1846 v h) (neg2 b79) (neg2 b25) b1 (neg2 b26) b132 b98 b76 (neg2 b86)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b14 : ¬ v 14 := u4x1 h.g1.c211 (neg2 b13) (neg2 b25) (neg2 b26)
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b4 : v 4 := u4x1 (d1298 v h) b14 (neg2 b79) (neg2 b86)
  have b119 : ¬ v 119 := u3x0 h.g5.c727 (neg2 b79) b14
  have b102 : ¬ v 102 := u3x0 h.g4.c602 (neg2 b79) b14
  have b136 : ¬ v 136 := u3x0 h.g6.c852 (neg2 b79) b14
  have b70 : ¬ v 70 := u4x0 h.g6.c832 b134 b135 b136
  have b60 : ¬ v 60 := u4x3 (d1362 v h) (neg2 b92) (neg2 b4) (neg2 b86)
  have b101 : ¬ v 101 := u2x0 h.g4.c591 b60
  have b68 : ¬ v 68 := u4x0 h.g4.c582 b100 b101 b102
  have b69 : v 69 := u3x1 h.g2.c430 b68 b70
  have b118 : v 118 := u4x2 h.g5.c707 (neg2 b69) b117 b119
  have b62 : v 62 := u2x1 h.g5.c716 (neg2 b118)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  exact u4x4 h.g1.c172 (neg2 b4) (neg2 b8) (neg2 b38) (neg2 b40)

theorem d1849 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 90 ∨ ¬ v 57 ∨ ¬ v 26 ∨ ¬ v 56 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b89 : ¬ v 89 := u6x0 (d1844 v h) (neg2 b81) (neg2 b26) (neg2 b56) (neg2 b86) (neg2 b20)
  have b27 : v 27 := u4x0 (d1254 v h) (neg2 b57) (neg2 b81) b89
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  exact u5x5 (d1267 v h) (neg2 b63) (neg2 b25) (neg2 b74) (neg2 b88) (neg2 b27)

theorem d1850 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 90 ∨ ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 56 ∨ ¬ v 74 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : ¬ v 21 := u4x1 h.g1.c276 (neg2 b20) (neg2 b26) (neg2 b27)
  have b88 : ¬ v 88 := u5x3 (d1267 v h) (neg2 b63) (neg2 b25) (neg2 b74) (neg2 b27)
  have b89 : ¬ v 89 := u3x0 h.g3.c494 (neg2 b56) b21
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d1851 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 19 ∨ v 76 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u5x0 (d1840 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b95 : ¬ v 95 := u6x0 (d1842 v h) b19 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b1 : ¬ v 1 := u7x0 (d1845 v h) (neg2 b26) b19 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b80 : ¬ v 80 := u6x2 (d1305 v h) b19 b97 b131 b114 (neg2 b74)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b44 : ¬ v 44 := u4x3 h.g2.c361 (neg2 b25) (neg2 b26) (neg2 b43)
  have b100 : ¬ v 100 := u3x0 h.g4.c590 (neg2 b63) b44
  have b117 : ¬ v 117 := u3x0 h.g5.c715 (neg2 b63) b44
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b79 : ¬ v 79 := u10x0 (d1848 v h) b135 b117 b100 b1 (neg2 b26) b19 (neg2 b74) b76 (neg2 b86)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b81 : ¬ v 81 := u9x0 (d1849 v h) b90 (neg2 b57) (neg2 b26) (neg2 b56) (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b61 : ¬ v 61 := u5x0 (d1213 v h) (neg2 b43) (neg2 b74) (neg2 b94) (neg2 b47)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b27 : ¬ v 27 := u8x0 (d1850 v h) b90 (neg2 b25) (neg2 b26) (neg2 b56) (neg2 b74) (neg2 b20) (neg2 b63)
  have b88 : ¬ v 88 := u3x0 h.g3.c487 (neg2 b57) b27
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b39 : v 39 := u3x2 h.g3.c497 (neg2 b89) (neg2 b62)
  exact u4x4 h.g1.c175 (neg2 b6) (neg2 b8) (neg2 b39) (neg2 b40)

theorem d1852 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 90 ∨ ¬ v 57 ∨ v 95 ∨ ¬ v 56 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b88 : ¬ v 88 := u3x0 h.g3.c487 (neg2 b57) b27
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b15 : ¬ v 15 := u4x1 h.g1.c201 (neg2 b14) (neg2 b20) (neg2 b21)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b81 : ¬ v 81 := u5x3 (d1648 v h) b27 b15 (neg2 b89) (neg2 b54)
  have b94 : ¬ v 94 := u5x0 (d1847 v h) (neg2 b31) (neg2 b59) (neg2 b43) (neg2 b63)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d1853 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 26 ∨ v 95 ∨ ¬ v 56 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b4 : ¬ v 4 := u4x0 h.g0.c126 (neg2 b6) (neg2 b20) (neg2 b21)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b81 : ¬ v 81 := u4x1 (d1465 v h) b26 (neg2 b86) b4
  have b94 : ¬ v 94 := u5x0 (d1847 v h) (neg2 b31) (neg2 b59) (neg2 b43) (neg2 b63)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d1854 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 89 ∨ ¬ v 57 ∨ v 95 ∨ ¬ v 56 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b27 : v 27 := u9x0 (d1852 v h) b90 (neg2 b57) b95 (neg2 b56) (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  exact u5x5 (d1267 v h) (neg2 b63) (neg2 b25) (neg2 b74) (neg2 b88) (neg2 b27)

theorem d1855 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 57 ∨ ¬ v 74 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  exact u5x5 (d1267 v h) (neg2 b63) (neg2 b25) (neg2 b74) (neg2 b88) (neg2 b27)

theorem d1856 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 79 ∨ v 19 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b1 : ¬ v 1 := u5x1 (d1656 v h) (neg2 b94) (neg2 b43) (neg2 b63) (neg2 b49)
  have b61 : ¬ v 61 := u5x0 (d1213 v h) (neg2 b43) (neg2 b74) (neg2 b94) (neg2 b47)
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b80 : ¬ v 80 := u6x2 (d1305 v h) b19 b97 b131 b114 (neg2 b74)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b4 : ¬ v 4 := u4x0 h.g1.c172 (neg2 b8) (neg2 b38) (neg2 b40)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b16 : ¬ v 16 := u4x1 h.g1.c247 (neg2 b14) (neg2 b38) (neg2 b40)
  have b54 : ¬ v 54 := u3x1 h.g3.c519 (neg2 b92) b16
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  exact u4x4 h.g1.c259 (neg2 b13) (neg2 b17) (neg2 b43) (neg2 b47)

theorem d1857 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 4 ∨ ¬ v 56 ∨ ¬ v 52 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g5.c743 (neg2 b121) (neg2 b52)
  have b21 : v 21 := u3x2 h.g5.c745 (neg2 b121) (neg2 b56)
  exact u4x4 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20) (neg2 b21)

theorem d1858 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 15 ∨ ¬ v 53 ∨ v 121 ∨ ¬ v 79 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  exact u6x6 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138 b104

theorem d1859 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 27 ∨ ¬ v 4 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 56 ∨ ¬ v 74 ∨ ¬ v 52 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b121 : ¬ v 121 := u5x0 (d1857 v h) (neg2 b4) (neg2 b56) (neg2 b52) (neg2 b20)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b15 : ¬ v 15 := u4x1 h.g1.c212 (neg2 b13) (neg2 b25) (neg2 b27)
  have b6 : v 6 := u6x0 (d1858 v h) b15 (neg2 b53) b121 (neg2 b79) (neg2 b52)
  have b21 : ¬ v 21 := u4x3 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20)
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  exact u6x6 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138 b104

theorem d1860 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 76 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u5x0 (d1840 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b95 : ¬ v 95 := u6x0 (d1842 v h) b19 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b26 : ¬ v 26 := u6x0 (d1851 v h) b19 b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b58 : ¬ v 58 := u3x1 h.g3.c470 (neg2 b86) b26
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b89 : ¬ v 89 := u8x0 (d1853 v h) b26 b95 (neg2 b56) (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b90 : v 90 := u9x0 (d1854 v h) b89 (neg2 b57) b95 (neg2 b56) (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b94 : ¬ v 94 := u6x0 (d1856 v h) (neg2 b79) b19 (neg2 b74) (neg2 b86) (neg2 b63)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b4 : v 4 := u4x3 (d1465 v h) b26 (neg2 b81) (neg2 b86)
  have b27 : v 27 := u4x0 (d1254 v h) (neg2 b57) (neg2 b81) b89
  have b53 : ¬ v 53 := u9x0 (d1859 v h) (neg2 b27) (neg2 b4) (neg2 b79) (neg2 b25) (neg2 b56) (neg2 b74) (neg2 b52) (neg2 b20)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b23 : ¬ v 23 := u4x3 h.g1.c203 (neg2 b14) (neg2 b17) (neg2 b20)
  have b80 : ¬ v 80 := u4x3 (d1780 v h) b23 b94 (neg2 b56)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  exact u4x4 h.g0.c112 (neg2 b4) (neg2 b8) (neg2 b14) (neg2 b16)

theorem d1861 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 121 ∨ v 13 ∨ ¬ v 54 ∨ v 98 ∨ ¬ v 4 ∨ v 64 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 86 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b1 : v 1 := u7x1 (d1768 v h) b13 (neg2 b79) (neg2 b54) b76 b132 b98
  have b94 : ¬ v 94 := u5x0 (d1656 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b6 : ¬ v 6 := u10x0 (d1660 v h) (neg2 b54) (neg2 b14) (neg2 b27) (neg2 b79) (neg2 b4) (neg2 b1) (neg2 b86) b138 (neg2 b74)
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b25 : ¬ v 25 := u9x0 (d1661 v h) b121 b104 (neg2 b90) (neg2 b96) (neg2 b1) (neg2 b43) b138 (neg2 b49)
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b15 : v 15 := u7x2 (d1667 v h) (neg2 b1) (neg2 b58) (neg2 b27) b6 b64 (neg2 b74)
  exact u4x4 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26) (neg2 b27)

theorem d1862 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 53 ∨ ¬ v 4 ∨ v 76 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : v 19 := u5x0 (d1860 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b88 : ¬ v 88 := u2x0 h.g3.c483 b53
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b3 : ¬ v 3 := u4x0 h.g0.c121 (neg2 b4) (neg2 b19) (neg2 b20)
  have b98 : ¬ v 98 := u3x0 h.g4.c568 (neg2 b52) b3
  have b74 : v 74 := u5x0 (d1840 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b44 : ¬ v 44 := u4x3 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b121 : ¬ v 121 := u5x0 (d1857 v h) (neg2 b4) (neg2 b56) (neg2 b52) (neg2 b20)
  have b90 : ¬ v 90 := u11x0 (d1861 v h) b121 b13 (neg2 b54) b98 (neg2 b4) b64 (neg2 b74) b76 (neg2 b86) (neg2 b63)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  exact u4x4 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20) (neg2 b21)

theorem d1863 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 4 ∨ v 76 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b19 : v 19 := u5x0 (d1860 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b3 : ¬ v 3 := u4x0 h.g0.c121 (neg2 b4) (neg2 b19) (neg2 b20)
  have b98 : ¬ v 98 := u3x0 h.g4.c568 (neg2 b52) b3
  have b74 : v 74 := u5x0 (d1840 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b44 : ¬ v 44 := u4x3 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b88 : ¬ v 88 := u2x0 h.g3.c483 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b56 : ¬ v 56 := u7x0 (d1862 v h) b53 (neg2 b4) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b94 : ¬ v 94 := u5x0 (d1800 v h) (neg2 b63) (neg2 b43) (neg2 b55) (neg2 b19)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b89 : ¬ v 89 := u6x0 (d1659 v h) (neg2 b4) (neg2 b81) (neg2 b86) b135 (neg2 b52)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b121 : v 121 := u11x1 (d1861 v h) (neg2 b90) b13 (neg2 b54) b98 (neg2 b4) b64 (neg2 b74) b76 (neg2 b86) (neg2 b63)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b1 : v 1 := u7x1 (d1768 v h) b13 (neg2 b79) (neg2 b54) b76 b132 b98
  have b6 : v 6 := u3x2 h.g5.c743 (neg2 b121) (neg2 b52)
  exact u10x10 (d1660 v h) (neg2 b6) (neg2 b54) (neg2 b14) (neg2 b27) (neg2 b79) (neg2 b4) (neg2 b1) (neg2 b86) b138 (neg2 b74)

theorem d1864 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 43 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  exact u4x4 h.g1.c258 (neg2 b13) (neg2 b16) (neg2 b43) (neg2 b46)

theorem d1865 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 89 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 4 ∨ ¬ v 19 ∨ ¬ v 43 ∨ ¬ v 52 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b45 : ¬ v 45 := u4x3 h.g2.c317 (neg2 b19) (neg2 b21) (neg2 b43)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b6 : ¬ v 6 := u4x1 h.g0.c126 (neg2 b4) (neg2 b20) (neg2 b21)
  have b88 : ¬ v 88 := u3x0 h.g3.c490 (neg2 b63) b45
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : ¬ v 79 := u6x4 (d1858 v h) b6 b15 (neg2 b53) b121 (neg2 b52)
  exact u2x2 h.g3.c499 (neg2 b90) b79

theorem d1866 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 4 ∨ v 76 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b74 : v 74 := u5x0 (d1840 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b19 : v 19 := u5x0 (d1860 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b53 : v 53 := u6x0 (d1863 v h) (neg2 b4) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b14 : ¬ v 14 := u4x1 h.g1.c196 (neg2 b13) (neg2 b19) (neg2 b20)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b21 : ¬ v 21 := u10x0 (d1865 v h) b89 (neg2 b13) (neg2 b53) (neg2 b4) (neg2 b19) (neg2 b43) (neg2 b52) (neg2 b20) (neg2 b63)
  have b91 : ¬ v 91 := u5x0 (d1864 v h) (neg2 b13) (neg2 b53) (neg2 b43) (neg2 b63)
  have b44 : ¬ v 44 := u4x3 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b80 : ¬ v 80 := u3x1 h.g3.c502 (neg2 b90) b21
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b60 : ¬ v 60 := u4x3 (d1362 v h) (neg2 b92) (neg2 b4) (neg2 b86)
  have b121 : ¬ v 121 := u5x0 (d1857 v h) (neg2 b4) (neg2 b56) (neg2 b52) (neg2 b20)
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b27 : ¬ v 27 := u4x3 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25)
  have b94 : ¬ v 94 := u5x0 (d1847 v h) (neg2 b31) (neg2 b59) (neg2 b43) (neg2 b63)
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d1867 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 76 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u5x0 (d1840 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b19 : v 19 := u5x0 (d1860 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b44 : ¬ v 44 := u4x3 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b53 : v 53 := u6x0 (d1863 v h) (neg2 b4) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b14 : ¬ v 14 := u4x1 h.g1.c196 (neg2 b13) (neg2 b19) (neg2 b20)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b91 : ¬ v 91 := u5x0 (d1864 v h) (neg2 b13) (neg2 b53) (neg2 b43) (neg2 b63)
  have b21 : ¬ v 21 := u10x0 (d1865 v h) b89 (neg2 b13) (neg2 b53) (neg2 b4) (neg2 b19) (neg2 b43) (neg2 b52) (neg2 b20) (neg2 b63)
  have b90 : ¬ v 90 := u6x0 (d1866 v h) (neg2 b4) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b57 : ¬ v 57 := u4x1 (d1855 v h) (neg2 b88) (neg2 b74) (neg2 b63)
  have b15 : ¬ v 15 := u4x1 h.g1.c257 (neg2 b13) (neg2 b43) (neg2 b45)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b121 : ¬ v 121 := u5x0 (d1857 v h) (neg2 b4) (neg2 b56) (neg2 b52) (neg2 b20)
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b80 : ¬ v 80 := u7x0 (d1523 v h) b104 b138 b121 b21 b15 (neg2 b53)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d1868 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 76 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u5x0 (d1867 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b74 : v 74 := u5x0 (d1840 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b19 : v 19 := u5x0 (d1860 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b44 : ¬ v 44 := u4x3 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b14 : ¬ v 14 := u4x1 h.g1.c196 (neg2 b13) (neg2 b19) (neg2 b20)
  have b91 : ¬ v 91 := u5x0 (d1864 v h) (neg2 b13) (neg2 b53) (neg2 b43) (neg2 b63)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b79 : ¬ v 79 := u4x2 (d1298 v h) b14 b4 (neg2 b86)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b57 : ¬ v 57 := u4x1 (d1855 v h) (neg2 b88) (neg2 b74) (neg2 b63)
  have b15 : ¬ v 15 := u4x1 h.g1.c257 (neg2 b13) (neg2 b43) (neg2 b45)
  have b21 : ¬ v 21 := u4x1 h.g2.c317 (neg2 b19) (neg2 b43) (neg2 b45)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  exact u7x7 (d1523 v h) (neg2 b80) b104 b138 b121 b21 b15 (neg2 b53)

theorem d1869 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 121 ∨ v 91 ∨ v 104 ∨ ¬ v 89 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b73 : ¬ v 73 := u4x0 h.g6.c857 b137 b138 b139
  have b71 : ¬ v 71 := u4x0 h.g4.c607 b103 b104 b105
  have b72 : ¬ v 72 := u4x0 h.g5.c732 b120 b121 b122
  exact u3x3 h.g2.c431 b71 b72 b73

theorem d1870 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 21 ∨ ¬ v 89 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  exact u4x4 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d1871 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 94 ∨ v 4 ∨ ¬ v 19 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b26 : ¬ v 26 := u4x3 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  exact u4x4 (d1465 v h) b26 (neg2 b81) (neg2 b86) b4

theorem d1872 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 76 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : ¬ v 53 := u5x0 (d1868 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b4 : ¬ v 4 := u5x0 (d1867 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b74 : v 74 := u5x0 (d1840 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b19 : v 19 := u5x0 (d1860 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b44 : ¬ v 44 := u4x3 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b91 : ¬ v 91 := u4x0 (d1481 v h) (neg2 b74) (neg2 b63) (neg2 b59)
  have b94 : ¬ v 94 := u5x0 (d1847 v h) (neg2 b31) (neg2 b59) (neg2 b43) (neg2 b63)
  have b58 : v 58 := u7x0 (d1871 v h) b94 b4 (neg2 b19) (neg2 b74) (neg2 b86) (neg2 b20)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b21 : ¬ v 21 := u5x1 (d1870 v h) (neg2 b58) (neg2 b89) (neg2 b86) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g1.c216 (neg2 b14) (neg2 b26) (neg2 b27)
  have b121 : v 121 := u6x1 (d1869 v h) b21 b91 b104 (neg2 b89) b138
  exact u3x3 h.g5.c744 (neg2 b121) (neg2 b54) b15

theorem d1873 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 49 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u4x4 h.g0.c93 (neg2 b1) (neg2 b7) (neg2 b43) (neg2 b46)

theorem d1874 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 86 ∨ ¬ v 63 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u5x0 (d1840 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b19 : v 19 := u5x0 (d1860 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b44 : ¬ v 44 := u4x3 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b4 : ¬ v 4 := u5x0 (d1867 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b53 : ¬ v 53 := u5x0 (d1868 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b88 : ¬ v 88 := u2x0 h.g3.c483 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b98 : ¬ v 98 := u3x0 h.g4.c569 (neg2 b54) b13
  have b89 : ¬ v 89 := u5x0 (d1872 v h) b76 (neg2 b86) (neg2 b20) (neg2 b63)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b1 : v 1 := u7x1 (d1768 v h) b13 (neg2 b79) (neg2 b54) b76 b132 b98
  have b94 : ¬ v 94 := u5x0 (d1656 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  have b120 : ¬ v 120 := u5x0 (d1665 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  have b103 : ¬ v 103 := u5x0 (d1664 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  have b58 : v 58 := u7x0 (d1871 v h) b94 b4 (neg2 b19) (neg2 b74) (neg2 b86) (neg2 b20)
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b91 : ¬ v 91 := u5x0 (d1873 v h) (neg2 b1) (neg2 b43) (neg2 b49) (neg2 b63)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b15 : ¬ v 15 := u4x1 h.g1.c201 (neg2 b14) (neg2 b20) (neg2 b21)
  have b5 : ¬ v 5 := u4x1 h.g0.c32 (neg2 b1) (neg2 b19) (neg2 b21)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b137 : v 137 := u8x7 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15
  exact u3x3 h.g6.c859 (neg2 b137) (neg2 b49) b5

theorem d1875 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 54 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b76 : v 76 := u4x0 (d1874 v h) (neg2 b86) (neg2 b63) (neg2 b20)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b44 : ¬ v 44 := u4x3 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b100 : ¬ v 100 := u3x0 h.g4.c590 (neg2 b63) b44
  have b117 : ¬ v 117 := u3x0 h.g5.c715 (neg2 b63) b44
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b79 : ¬ v 79 := u3x1 h.g3.c451 (neg2 b76) b13
  have b53 : ¬ v 53 := u3x1 h.g2.c435 (neg2 b74) b13
  have b115 : ¬ v 115 := u3x0 h.g5.c694 (neg2 b54) b13
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b98 : ¬ v 98 := u3x0 h.g4.c569 (neg2 b54) b13
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : ¬ v 88 := u2x0 h.g3.c483 b53
  have b1 : v 1 := u6x0 (d1154 v h) (neg2 b49) b98 b115 b132 (neg2 b77)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b2 : ¬ v 2 := u4x1 h.g0.c31 (neg2 b1) (neg2 b19) (neg2 b20)
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b4 : v 4 := u4x1 (d1293 v h) b2 (neg2 b77) (neg2 b86)
  have b119 : ¬ v 119 := u3x0 h.g5.c725 (neg2 b77) b2
  have b102 : ¬ v 102 := u3x0 h.g4.c600 (neg2 b77) b2
  have b136 : ¬ v 136 := u3x0 h.g6.c850 (neg2 b77) b2
  have b70 : v 70 := u8x1 (d1233 v h) (neg2 b89) b100 b117 b119 b102 (neg2 b4) (neg2 b86)
  exact u4x4 h.g6.c832 (neg2 b70) b134 b135 b136

theorem d1876 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 91 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b76 : v 76 := u4x0 (d1874 v h) (neg2 b86) (neg2 b63) (neg2 b20)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b19 : ¬ v 19 := u6x0 (d1875 v h) (neg2 b54) (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b80 : ¬ v 80 := u3x1 h.g3.c452 (neg2 b76) b19
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b95 : ¬ v 95 := u6x0 (d1842 v h) b19 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b1 : v 1 := u6x1 (d1694 v h) b19 (neg2 b77) b132 (neg2 b49) (neg2 b56)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b94 : ¬ v 94 := u5x0 (d1656 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  have b26 : ¬ v 26 := u7x1 (d1845 v h) (neg2 b1) b19 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b4 : ¬ v 4 := u4x0 h.g0.c112 (neg2 b8) (neg2 b14) (neg2 b16)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : ¬ v 81 := u4x1 (d1465 v h) b26 (neg2 b86) b4
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d1877 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 79 ∨ ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 77 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  exact u4x4 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b13) (neg2 b14)

theorem d1879 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 2 ∨ ¬ v 1 ∨ v 91 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u4x0 (d1874 v h) (neg2 b86) (neg2 b63) (neg2 b20)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b54 : ¬ v 54 := u6x0 (d1876 v h) b91 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b88 : ¬ v 88 := u4x1 (d1631 v h) (neg2 b63) (neg2 b1) (neg2 b74)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b94 : ¬ v 94 := u5x0 (d1656 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  have b80 : ¬ v 80 := u3x1 h.g3.c452 (neg2 b76) b19
  have b95 : ¬ v 95 := u6x0 (d1842 v h) b19 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  exact u8x8 (d1588 v h) b2 (neg2 b77) (neg2 b81) (neg2 b49) b89 (neg2 b92) (neg2 b86) (neg2 b5)

theorem d1880 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 1 ∨ v 91 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u4x0 (d1874 v h) (neg2 b86) (neg2 b63) (neg2 b20)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b54 : ¬ v 54 := u6x0 (d1876 v h) b91 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b88 : ¬ v 88 := u4x1 (d1631 v h) (neg2 b63) (neg2 b1) (neg2 b74)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b4 : v 4 := u6x0 (d1877 v h) (neg2 b79) (neg2 b1) (neg2 b13) (neg2 b77) (neg2 b86)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b84 : ¬ v 84 := u4x0 (d1337 v h) (neg2 b1) (neg2 b90) (neg2 b76)
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b94 : ¬ v 94 := u5x0 (d1656 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  have b19 : v 19 := u8x0 (d1879 v h) b2 (neg2 b1) b91 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b44 : ¬ v 44 := u4x3 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b80 : ¬ v 80 := u3x1 h.g3.c502 (neg2 b90) b21
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b6 : v 6 := u7x4 (d1663 v h) (neg2 b53) (neg2 b90) (neg2 b1) b15 b138 (neg2 b74)
  have b58 : ¬ v 58 := u10x0 (d1747 v h) b138 (neg2 b4) (neg2 b86) b139 b105 b122 b15 (neg2 b6) (neg2 b53)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b81 : ¬ v 81 := u8x2 (d1588 v h) b2 (neg2 b77) (neg2 b49) b89 (neg2 b92) (neg2 b86) (neg2 b5)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d1881 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 91 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : ¬ v 54 := u6x0 (d1876 v h) b91 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b76 : v 76 := u4x0 (d1874 v h) (neg2 b86) (neg2 b63) (neg2 b20)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b88 : ¬ v 88 := u4x1 (d1631 v h) (neg2 b63) (neg2 b1) (neg2 b74)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b4 : v 4 := u6x0 (d1877 v h) (neg2 b79) (neg2 b1) (neg2 b13) (neg2 b77) (neg2 b86)
  have b2 : v 2 := u7x0 (d1880 v h) (neg2 b1) b91 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  exact u7x7 (d1663 v h) (neg2 b53) (neg2 b90) (neg2 b1) b15 b6 b138 (neg2 b74)

theorem d1882 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 1 ∨ ¬ v 43 ∨ ¬ v 74 ∨ ¬ v 77 ∨ ¬ v 86 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b3 : v 3 := u5x0 (d1230 v h) b1 (neg2 b52) (neg2 b49) (neg2 b77)
  have b44 : ¬ v 44 := u4x3 h.g1.c181 (neg2 b3) (neg2 b4) (neg2 b43)
  have b19 : ¬ v 19 := u4x2 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b20)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b56 : v 56 := u2x1 h.g2.c424 b55
  exact u6x6 (d1694 v h) b19 b1 (neg2 b77) b132 (neg2 b49) (neg2 b56)

theorem d1883 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 1 ∨ ¬ v 74 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  exact u6x6 (d1694 v h) b19 b1 (neg2 b77) b132 (neg2 b49) (neg2 b56)

theorem d1884 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b76 : v 76 := u4x0 (d1874 v h) (neg2 b86) (neg2 b63) (neg2 b20)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b54 : ¬ v 54 := u6x0 (d1876 v h) b91 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b1 : ¬ v 1 := u6x0 (d1881 v h) b91 (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b3 : v 3 := u5x0 (d1230 v h) b1 (neg2 b52) (neg2 b49) (neg2 b77)
  have b4 : ¬ v 4 := u7x0 (d1882 v h) b1 (neg2 b43) (neg2 b74) (neg2 b77) (neg2 b86) (neg2 b20)
  have b19 : v 19 := u4x0 (d1883 v h) b1 (neg2 b74) (neg2 b77)
  have b44 : ¬ v 44 := u4x3 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43)
  have b14 : ¬ v 14 := u4x1 h.g1.c196 (neg2 b13) (neg2 b19) (neg2 b20)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b79 : ¬ v 79 := u4x2 (d1298 v h) b14 b4 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b57 : ¬ v 57 := u4x1 (d1855 v h) (neg2 b88) (neg2 b74) (neg2 b63)
  have b15 : ¬ v 15 := u4x1 h.g1.c257 (neg2 b13) (neg2 b43) (neg2 b45)
  have b6 : ¬ v 6 := u4x1 h.g1.c182 (neg2 b3) (neg2 b43) (neg2 b45)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : ¬ v 21 := u4x1 h.g2.c317 (neg2 b19) (neg2 b43) (neg2 b45)
  exact u7x7 (d1523 v h) (neg2 b80) b104 b138 b121 b21 b15 (neg2 b53)

theorem d1885 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b91 : v 91 := u5x0 (d1884 v h) (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b54 : ¬ v 54 := u6x1 (d1875 v h) (neg2 b19) (neg2 b74) (neg2 b86) (neg2 b20) (neg2 b63)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  exact u5x5 (d1864 v h) (neg2 b91) (neg2 b13) (neg2 b53) (neg2 b43) (neg2 b63)

theorem d1887 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 86 ∨ v 120 ∨ v 103 ∨ v 137 ∨ v 15 ∨ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : ¬ v 53 := u4x2 (d1691 v h) b14 (neg2 b79) b86
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b54 : v 54 := u2x1 h.g2.c423 b53
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d1889 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 85 ∨ v 14 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b87 : ¬ v 87 := u3x0 h.g3.c476 (neg2 b79) b14
  have b86 : ¬ v 86 := u4x3 (d1298 v h) b14 b4 (neg2 b79)
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d1890 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 21 ∨ v 15 ∨ v 14 ∨ v 16 ∨ v 8 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b92 : ¬ v 92 := u3x0 h.g3.c518 (neg2 b52) b8
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b91 : ¬ v 91 := u3x0 h.g3.c511 (neg2 b53) b16
  have b80 : ¬ v 80 := u7x0 (d1523 v h) b104 b138 b121 b21 b15 (neg2 b53)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d1891 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 120 ∨ v 103 ∨ v 137 ∨ v 15 ∨ v 14 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b86 : ¬ v 86 := u4x3 (d1298 v h) b14 b4 (neg2 b79)
  exact u7x7 (d1887 v h) (neg2 b79) b86 b120 b103 b137 b15 b14

theorem d1892 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 86 ∨ ¬ v 89 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b57 : v 57 := u2x0 h.g2.c425 b58
  exact u7x7 (d1803 v h) b26 (neg2 b57) b135 b118 b4 b101 b86

theorem d1893 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 15 ∨ v 4 ∨ v 14 ∨ v 16 ∨ v 8 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : v 51 := u8x0 (d1890 v h) b21 b15 b14 b16 b8 b6 b4
  have b88 : ¬ v 88 := u3x0 h.g3.c485 (neg2 b51) b6
  have b91 : ¬ v 91 := u3x0 h.g3.c510 (neg2 b51) b8
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b79 : ¬ v 79 := u7x0 (d1891 v h) b120 b103 b137 b15 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u6x6 (d1869 v h) b21 b121 b91 b104 (neg2 b89) b138

theorem d1894 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 20 ∨ v 15 ∨ v 14 ∨ v 16 ∨ v 8 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b88 : ¬ v 88 := u3x0 h.g3.c485 (neg2 b51) b6
  have b91 : ¬ v 91 := u3x0 h.g3.c510 (neg2 b51) b8
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b79 : ¬ v 79 := u7x0 (d1891 v h) b120 b103 b137 b15 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b118 : ¬ v 118 := u3x0 h.g5.c719 (neg2 b54) b14
  have b135 : ¬ v 135 := u3x0 h.g6.c844 (neg2 b54) b14
  have b101 : ¬ v 101 := u3x0 h.g4.c594 (neg2 b54) b14
  have b92 : ¬ v 92 := u3x0 h.g3.c519 (neg2 b54) b16
  have b80 : ¬ v 80 := u8x7 (d1774 v h) b20 b100 b134 b117 b118 b101 b135
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d1895 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 15 ∨ v 4 ∨ v 14 ∨ v 16 ∨ v 8 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : ¬ v 51 := u8x0 (d1894 v h) b20 b15 b14 b16 b8 b6 b4
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b92 : ¬ v 92 := u3x0 h.g3.c518 (neg2 b52) b8
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b91 : ¬ v 91 := u3x0 h.g3.c511 (neg2 b53) b16
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : ¬ v 80 := u8x7 (d1774 v h) b20 b100 b134 b117 b118 b101 b135
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d1896 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 8 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b1) (neg2 b7) (neg2 b13)
  have b14 : ¬ v 14 := u4x3 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b13)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b21 : v 21 := u7x0 (d1893 v h) b15 b4 b14 b16 b8 b6
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  exact u7x7 (d1895 v h) b20 b15 b4 b14 b16 b8 b6

theorem d1907 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 120 ∨ v 103 ∨ v 137 ∨ v 91 ∨ v 14 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b86 : ¬ v 86 := u4x3 (d1298 v h) b14 b4 (neg2 b79)
  have b15 : v 15 := u7x4 (d1891 v h) (neg2 b79) b120 b103 b137 b14 b4
  have b53 : ¬ v 53 := u4x2 (d1691 v h) b14 (neg2 b79) b86
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b15)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b93 : ¬ v 93 := u3x0 h.g3.c527 (neg2 b79) b16
  have b92 : ¬ v 92 := u3x0 h.g3.c519 (neg2 b54) b16
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d1908 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 92 ∨ ¬ v 16 ∨ v 15 ∨ ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b57 : ¬ v 57 := u7x2 (d1582 v h) (neg2 b2) (neg2 b16) (neg2 b7) (neg2 b5) (neg2 b54) (neg2 b81)
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b28 : ¬ v 28 := u4x3 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b27)
  exact u3x3 h.g3.c520 (neg2 b92) (neg2 b58) b28

theorem d1909 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  exact u4x4 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b27) (neg2 b28)

theorem d1910 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 85 ∨ ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : ¬ v 44 := u4x3 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43)
  have b63 : ¬ v 63 := u3x1 h.g3.c465 (neg2 b85) b44
  have b64 : ¬ v 64 := u3x1 h.g3.c498 (neg2 b89) b45
  exact u2x2 h.g2.c428 b63 b64

theorem d1911 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 85 ∨ ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : ¬ v 39 := u4x3 h.g0.c77 (neg2 b1) (neg2 b5) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g0.c76 (neg2 b1) (neg2 b2) (neg2 b37)
  have b62 : ¬ v 62 := u3x1 h.g3.c497 (neg2 b89) b39
  have b61 : ¬ v 61 := u3x1 h.g3.c464 (neg2 b85) b38
  exact u2x2 h.g2.c427 b61 b62

theorem d1912 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 85 ∨ ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u4x3 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b31)
  have b33 : ¬ v 33 := u4x3 h.g0.c62 (neg2 b1) (neg2 b5) (neg2 b31)
  have b59 : ¬ v 59 := u3x1 h.g3.c463 (neg2 b85) b32
  have b60 : ¬ v 60 := u3x1 h.g3.c496 (neg2 b89) b33
  exact u2x2 h.g2.c426 b59 b60

theorem d1913 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 31 ∨ v 37 ∨ v 43 ∨ v 101 ∨ v 135 ∨ v 118 ∨ ¬ v 51 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d1914 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 14 ∨ v 8 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b13 : ¬ v 13 := u8x0 (d1896 v h) b8 (neg2 b7) b6 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b88 : ¬ v 88 := u3x0 h.g3.c485 (neg2 b51) b6
  have b91 : ¬ v 91 := u3x0 h.g3.c510 (neg2 b51) b8
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b79 : ¬ v 79 := u9x0 (d1907 v h) b120 b103 b137 b91 b14 (neg2 b7) (neg2 b5) b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b75 : ¬ v 75 := u3x0 h.g2.c443 (neg2 b54) b13
  have b86 : ¬ v 86 := u3x0 h.g3.c468 (neg2 b54) b14
  have b118 : ¬ v 118 := u3x0 h.g5.c719 (neg2 b54) b14
  have b135 : ¬ v 135 := u3x0 h.g6.c844 (neg2 b54) b14
  have b101 : ¬ v 101 := u3x0 h.g4.c594 (neg2 b54) b14
  have b78 : ¬ v 78 := u5x3 (d1790 v h) b14 (neg2 b51) (neg2 b54) b4
  have b25 : ¬ v 25 := u10x0 (d1892 v h) b101 b135 b118 b86 (neg2 b89) (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b43 : ¬ v 43 := u6x0 (d1910 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1911 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1912 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b76 : ¬ v 76 := u9x0 (d1913 v h) b31 b37 b43 b101 b135 b118 (neg2 b51) b4
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b114 : ¬ v 114 := u4x0 (d1017 v h) (neg2 b85) (neg2 b74) (neg2 b49)
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b63 : ¬ v 63 := u3x1 h.g2.c440 (neg2 b74) b43
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b131 : ¬ v 131 := u2x0 h.g6.c808 b63
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b92 : ¬ v 92 := u5x1 (d1909 v h) (neg2 b58) (neg2 b89) (neg2 b7) (neg2 b5)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u8x0 (d1774 v h) b100 b134 b117 b118 b101 b135 (neg2 b80)
  have b19 : v 19 := u6x0 (d1305 v h) b97 (neg2 b80) b131 b114 (neg2 b74)
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19) (neg2 b20)

theorem d1915 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 15 ∨ ¬ v 86 ∨ ¬ v 53 ∨ v 104 ∨ v 121 ∨ v 138 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20) (neg2 b21)

theorem d1916 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 86 ∨ ¬ v 88 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u7x6 (d1395 v h) (neg2 b7) (neg2 b91) b4 (neg2 b2) (neg2 b5) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b33) (neg2 b34)

theorem d1917 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 8 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : ¬ v 13 := u8x0 (d1896 v h) b8 (neg2 b7) b6 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u9x0 (d1914 v h) b14 b8 (neg2 b7) b6 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b92 : ¬ v 92 := u3x0 h.g3.c518 (neg2 b52) b8
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b78 : ¬ v 78 := u8x0 (d1805 v h) b135 b101 b118 b4 b134 b117 b100
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b91 : ¬ v 91 := u7x0 (d1916 v h) (neg2 b86) (neg2 b88) (neg2 b7) (neg2 b5) b4 (neg2 b2)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b55 : ¬ v 55 := u4x1 (d1319 v h) b21 (neg2 b80) b89
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b56 : v 56 := u2x1 h.g2.c424 b55
  exact u3x3 h.g2.c444 (neg2 b75) (neg2 b56) b19

theorem d1918 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 91 ∨ ¬ v 51 ∨ v 16 ∨ v 15 ∨ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b52 : ¬ v 52 := u3x1 h.g3.c493 (neg2 b89) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b92 : ¬ v 92 := u3x0 h.g3.c519 (neg2 b54) b16
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b78 : ¬ v 78 := u7x5 (d1103 v h) b6 b104 b138 b121 (neg2 b51) b137
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b119 : ¬ v 119 := u3x0 h.g5.c728 (neg2 b80) b20
  have b136 : ¬ v 136 := u3x0 h.g6.c853 (neg2 b80) b20
  have b102 : ¬ v 102 := u3x0 h.g4.c603 (neg2 b80) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d1919 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 16 ∨ v 15 ∨ v 13 ∨ v 8 ∨ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : ¬ v 88 := u3x0 h.g3.c485 (neg2 b51) b6
  have b91 : ¬ v 91 := u3x0 h.g3.c510 (neg2 b51) b8
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b89 : ¬ v 89 := u9x0 (d1918 v h) b91 (neg2 b51) b16 b15 b6 (neg2 b5) b4 (neg2 b2)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b93 : ¬ v 93 := u3x0 h.g3.c527 (neg2 b79) b16
  have b54 : ¬ v 54 := u8x7 (d1123 v h) b15 b139 b122 b120 b105 b103 b137
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b75 : v 75 := u4x3 (d1697 v h) b13 (neg2 b79) (neg2 b53)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d1920 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 92 ∨ ¬ v 52 ∨ v 16 ∨ v 15 ∨ v 13 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b93 : ¬ v 93 := u3x0 h.g3.c527 (neg2 b79) b16
  have b53 : ¬ v 53 := u6x2 (d1858 v h) b6 b15 b121 (neg2 b79) (neg2 b52)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b75 : ¬ v 75 := u3x0 h.g2.c443 (neg2 b54) b13
  have b74 : ¬ v 74 := u9x1 (d1555 v h) (neg2 b55) (neg2 b1) b105 b122 b139 b15 (neg2 b54) (neg2 b5)
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d1921 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 15 ∨ ¬ v 1 ∨ v 13 ∨ v 8 ∨ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : ¬ v 51 := u10x0 (d1919 v h) b16 b15 b13 b8 b6 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b92 : ¬ v 92 := u3x0 h.g3.c518 (neg2 b52) b8
  have b79 : ¬ v 79 := u9x0 (d1920 v h) b92 (neg2 b52) b16 b15 b13 b6 (neg2 b5) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b91 : ¬ v 91 := u3x0 h.g3.c511 (neg2 b53) b16
  have b78 : ¬ v 78 := u8x0 (d1086 v h) b121 b138 b104 b120 b103 b6 b137
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  exact u10x10 (d1915 v h) (neg2 b80) b15 (neg2 b86) (neg2 b53) b104 b121 b138 (neg2 b5) b4 (neg2 b2)

theorem d1922 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 7 ∨ ¬ v 1 ∨ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u8x0 (d1896 v h) b8 (neg2 b7) b6 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b14 : v 14 := u8x0 (d1917 v h) b8 (neg2 b7) b6 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  exact u9x9 (d1921 v h) b16 b15 (neg2 b1) b13 b8 b6 (neg2 b5) b4 (neg2 b2)

theorem d1923 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  exact u7x7 (d1922 v h) b8 (neg2 b7) (neg2 b1) b6 (neg2 b5) b4 (neg2 b2)

theorem d1924 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 76 ∨ ¬ v 85 ∨ v 25 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 91 ∨ ¬ v 89 ∨ v 100 ∨ v 134 ∨ v 117 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b37 : ¬ v 37 := u6x0 (d1911 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x2 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b21)
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b80 : ¬ v 80 := u8x7 (d1774 v h) b20 b100 b134 b117 b118 b101 b135
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b75 : ¬ v 75 := u3x0 h.g2.c444 (neg2 b56) b19
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b61 : ¬ v 61 := u3x1 h.g2.c439 (neg2 b74) b37
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b58 : v 58 := u2x1 h.g2.c425 b57
  exact u4x4 (d1674 v h) (neg2 b89) (neg2 b58) (neg2 b92) (neg2 b62)

theorem d1925 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 91 ∨ v 86 ∨ ¬ v 89 ∨ v 120 ∨ v 103 ∨ v 137 ∨ ¬ v 51 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c719 (neg2 b54) b14
  have b135 : ¬ v 135 := u3x0 h.g6.c844 (neg2 b54) b14
  have b101 : ¬ v 101 := u3x0 h.g4.c594 (neg2 b54) b14
  have b78 : ¬ v 78 := u5x3 (d1790 v h) b14 (neg2 b51) (neg2 b54) b4
  have b25 : ¬ v 25 := u10x0 (d1892 v h) b101 b135 b118 b86 (neg2 b89) (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b43 : ¬ v 43 := u6x0 (d1910 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1911 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1912 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b76 : ¬ v 76 := u9x0 (d1913 v h) b31 b37 b43 b101 b135 b118 (neg2 b51) b4
  have b21 : ¬ v 21 := u15x0 (d1924 v h) b76 (neg2 b85) b25 b101 b135 b118 b91 (neg2 b89) b100 b134 b117 (neg2 b5) (neg2 b2) (neg2 b1)
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b74 : ¬ v 74 := u3x0 h.g2.c436 (neg2 b55) b19
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b15 : v 15 := u8x0 (d1123 v h) b139 b122 b120 b105 b103 b137 (neg2 b54)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  exact u4x4 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13) (neg2 b15)

theorem d1926 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 89 ∨ ¬ v 51 ∨ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : ¬ v 52 := u3x1 h.g3.c493 (neg2 b89) b6
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b14 : v 14 := u12x0 (d1925 v h) b91 b86 (neg2 b89) b120 b103 b137 (neg2 b51) (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b78 : ¬ v 78 := u7x5 (d1103 v h) b6 b104 b138 b121 (neg2 b51) b137
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b43 : ¬ v 43 := u6x0 (d1910 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1911 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1912 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b25 : ¬ v 25 := u10x0 (d1892 v h) b101 b135 b118 b86 (neg2 b89) (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b76 : ¬ v 76 := u9x0 (d1913 v h) b31 b37 b43 b101 b135 b118 (neg2 b51) b4
  exact u15x15 (d1924 v h) (neg2 b21) b76 (neg2 b85) b25 b101 b135 b118 b91 (neg2 b89) b100 b134 b117 (neg2 b5) (neg2 b2) (neg2 b1)

theorem d1927 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 74 ∨ ¬ v 91 ∨ v 86 ∨ ¬ v 89 ∨ ¬ v 51 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b118 : ¬ v 118 := u3x0 h.g5.c719 (neg2 b54) b14
  have b135 : ¬ v 135 := u3x0 h.g6.c844 (neg2 b54) b14
  have b101 : ¬ v 101 := u3x0 h.g4.c594 (neg2 b54) b14
  have b78 : ¬ v 78 := u5x3 (d1790 v h) b14 (neg2 b51) (neg2 b54) b4
  have b25 : ¬ v 25 := u10x0 (d1892 v h) b101 b135 b118 b86 (neg2 b89) (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b43 : ¬ v 43 := u6x0 (d1910 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1911 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1912 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b76 : ¬ v 76 := u9x0 (d1913 v h) b31 b37 b43 b101 b135 b118 (neg2 b51) b4
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b62 : ¬ v 62 := u3x1 h.g2.c447 (neg2 b75) b37
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g2.c352 (neg2 b26) (neg2 b28) (neg2 b38) (neg2 b40)

theorem d1928 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 51 ∨ v 7 ∨ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b52 : ¬ v 52 := u3x1 h.g3.c493 (neg2 b89) b6
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b91 : v 91 := u8x0 (d1926 v h) (neg2 b89) (neg2 b51) b6 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u3x1 h.g3.c509 (neg2 b91) b7
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b14 : v 14 := u10x0 (d1927 v h) b74 (neg2 b91) b86 (neg2 b89) (neg2 b51) (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b75 : ¬ v 75 := u3x0 h.g2.c443 (neg2 b54) b13
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b78 : ¬ v 78 := u7x5 (d1103 v h) b6 b104 b138 b121 (neg2 b51) b137
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b43 : ¬ v 43 := u6x0 (d1910 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1911 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1912 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d1929 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 79 ∨ ¬ v 51 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b119 : ¬ v 119 := u3x0 h.g5.c727 (neg2 b79) b14
  have b102 : ¬ v 102 := u3x0 h.g4.c602 (neg2 b79) b14
  have b136 : ¬ v 136 := u3x0 h.g6.c852 (neg2 b79) b14
  have b86 : ¬ v 86 := u4x3 (d1298 v h) b14 b4 (neg2 b79)
  have b53 : ¬ v 53 := u4x2 (d1691 v h) b14 (neg2 b79) b86
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b118 : ¬ v 118 := u3x0 h.g5.c719 (neg2 b54) b14
  have b135 : ¬ v 135 := u3x0 h.g6.c844 (neg2 b54) b14
  have b101 : ¬ v 101 := u3x0 h.g4.c594 (neg2 b54) b14
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d1930 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : ¬ v 19 := u4x2 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b21)
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  exact u2x2 h.g2.c424 b55 b56

theorem d1931 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 16 ∨ ¬ v 91 ∨ ¬ v 85 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g1.c262 (neg2 b14) (neg2 b16) (neg2 b44) (neg2 b46)

theorem d1932 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 138 ∨ ¬ v 85 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u4x3 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b31)
  have b33 : ¬ v 33 := u4x3 h.g0.c62 (neg2 b1) (neg2 b5) (neg2 b31)
  have b59 : ¬ v 59 := u3x1 h.g3.c463 (neg2 b85) b32
  have b60 : ¬ v 60 := u3x1 h.g6.c872 (neg2 b138) b33
  exact u2x2 h.g2.c426 b59 b60

theorem d1933 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 92 ∨ ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 90 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b75 : v 75 := u4x3 (d1697 v h) b13 (neg2 b79) (neg2 b53)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b21 : ¬ v 21 := u6x0 (d1930 v h) (neg2 b85) (neg2 b75) (neg2 b5) (neg2 b2) (neg2 b1)
  have b80 : ¬ v 80 := u3x1 h.g3.c502 (neg2 b90) b21
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b63 : ¬ v 63 := u5x0 (d1931 v h) (neg2 b16) (neg2 b91) (neg2 b85) (neg2 b14)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b45 : ¬ v 45 := u4x3 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43)
  have b121 : ¬ v 121 := u3x0 h.g6.c748 (neg2 b64) b45
  have b104 : ¬ v 104 := u3x0 h.g5.c623 (neg2 b64) b45
  have b138 : v 138 := u6x4 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b104
  have b31 : ¬ v 31 := u6x0 (d1932 v h) (neg2 b138) (neg2 b85) (neg2 b5) (neg2 b2) (neg2 b1)
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g1.c232 (neg2 b14) (neg2 b16) (neg2 b32) (neg2 b34)

theorem d1934 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 7 ∨ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : ¬ v 88 := u3x0 h.g3.c485 (neg2 b51) b6
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b89 : ¬ v 89 := u8x0 (d1928 v h) (neg2 b51) b7 b6 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b78 : ¬ v 78 := u3x1 h.g3.c501 (neg2 b90) b6
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b54 : ¬ v 54 := u8x7 (d1123 v h) b15 b139 b122 b120 b105 b103 b137
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b75 : v 75 := u4x3 (d1697 v h) b13 (neg2 b79) (neg2 b53)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b92 : ¬ v 92 := u3x0 h.g3.c517 (neg2 b50) b7
  have b85 : ¬ v 85 := u8x0 (d1933 v h) b92 (neg2 b53) (neg2 b14) (neg2 b90) (neg2 b5) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  exact u6x6 (d1858 v h) b6 b15 (neg2 b53) b121 (neg2 b79) (neg2 b52)

theorem d1935 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 86 ∨ ¬ v 88 ∨ v 7 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b27)
  have b74 : ¬ v 74 := u3x0 h.g2.c437 (neg2 b57) b25
  have b81 : ¬ v 81 := u4x1 (d1465 v h) b26 (neg2 b86) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u5x5 (d1494 v h) (neg2 b49) (neg2 b35) (neg2 b94) (neg2 b33) (neg2 b88)

theorem d1936 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 86 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u4x3 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b31)
  have b33 : ¬ v 33 := u4x3 h.g0.c62 (neg2 b1) (neg2 b5) (neg2 b31)
  have b60 : ¬ v 60 := u3x1 h.g3.c471 (neg2 b86) b32
  have b59 : ¬ v 59 := u3x1 h.g3.c488 (neg2 b88) b33
  exact u2x2 h.g2.c426 b59 b60

end Cached8101.SixReverse
