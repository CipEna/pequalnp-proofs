import PEqualNP.Research.L_meta_8101.L_meta_8101_ReverseSixRup02

namespace Cached8101.SixReverse

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d2213 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 94 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 90 ∨ ¬ v 75 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b80 : ¬ v 80 := u8x0 (d2205 v h) (neg2 b15) (neg2 b14) b134 b117 b100 (neg2 b85) (neg2 b90)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b16 : ¬ v 16 := u9x0 (d2212 v h) (neg2 b91) (neg2 b15) b94 (neg2 b85) b4 (neg2 b90) (neg2 b75) (neg2 b1)
  have b53 : ¬ v 53 := u3x1 h.g3.c511 (neg2 b91) b16
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b26 : ¬ v 26 := u4x2 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b27)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : ¬ v 58 := u5x1 (d2003 v h) (neg2 b81) b26 (neg2 b51) b4
  exact u2x2 h.g2.c425 b57 b58

theorem d2214 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 81 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 51 ∨ v 4 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b26 : v 26 := u5x2 (d2003 v h) (neg2 b81) (neg2 b58) (neg2 b51) b4
  exact u4x4 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25) (neg2 b26)

theorem d2215 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 57 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g1.c145 (neg2 b6) (neg2 b8) (neg2 b27) (neg2 b28)

theorem d2216 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 4 ∨ ¬ v 90 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b94 : ¬ v 94 := u12x0 (d2211 v h) (neg2 b85) b4 (neg2 b90) b101 b135 b138 b104 b121 b118 (neg2 b75) b92
  have b15 : ¬ v 15 := u8x0 (d2213 v h) b94 (neg2 b85) b4 (neg2 b90) (neg2 b75) b92 (neg2 b1)
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  have b53 : ¬ v 53 := u6x1 (d1260 v h) b15 (neg2 b79) b121 b138 b104
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b58 : ¬ v 58 := u7x0 (d2214 v h) (neg2 b81) (neg2 b13) (neg2 b14) (neg2 b51) b4 (neg2 b75)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  have b91 : ¬ v 91 := u5x0 (d2215 v h) (neg2 b57) (neg2 b27) (neg2 b6) (neg2 b51)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  exact u5x5 (d1843 v h) (neg2 b90) (neg2 b80) (neg2 b81) (neg2 b26) (neg2 b20)

theorem d2217 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 78 ∨ ¬ v 14 ∨ v 4 ∨ ¬ v 79 ∨ ¬ v 75 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b51 : ¬ v 51 := u6x3 (d2110 v h) b4 (neg2 b78) b118 b101 b135
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b13 : ¬ v 13 := u4x2 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b15)
  have b93 : ¬ v 93 := u5x0 (d2016 v h) (neg2 b78) (neg2 b15) (neg2 b79) (neg2 b6)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b53 : v 53 := u2x0 h.g2.c423 b54
  exact u12x12 (d2018 v h) (neg2 b91) (neg2 b78) b86 (neg2 b15) (neg2 b79) (neg2 b53) (neg2 b14) (neg2 b50) (neg2 b6) b4 (neg2 b3) (neg2 b1)

theorem d2218 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 137 ∨ ¬ v 55 ∨ v 15 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2219 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 134 ∨ ¬ v 55 ∨ ¬ v 78 ∨ v 4 ∨ v 101 ∨ v 135 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b100 : ¬ v 100 := u3x0 h.g4.c587 (neg2 b55) b20
  have b117 : ¬ v 117 := u3x0 h.g5.c712 (neg2 b55) b20
  exact u8x8 (d1805 v h) (neg2 b78) b135 b101 b118 b4 b134 b117 b100

theorem d2220 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 55 ∨ ¬ v 26 ∨ ¬ v 57 ∨ v 15 ∨ ¬ v 78 ∨ v 4 ∨ ¬ v 79 ∨ v 101 ∨ v 135 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b134 : ¬ v 134 := u2x0 h.g6.c833 b63
  have b137 : ¬ v 137 := u2x0 h.g6.c858 b63
  have b21 : v 21 := u8x0 (d2218 v h) b137 (neg2 b55) b15 (neg2 b79) b138 b104 b121
  have b20 : v 20 := u8x0 (d2219 v h) b134 (neg2 b55) (neg2 b78) b4 b101 b135 b118
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2221 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 55 ∨ v 15 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  exact u8x8 (d2218 v h) b21 b137 (neg2 b55) b15 (neg2 b79) b138 b104 b121

theorem d2222 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 15 ∨ ¬ v 78 ∨ v 4 ∨ ¬ v 79 ∨ v 101 ∨ v 135 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b63 : v 63 := u14x0 (d2220 v h) (neg2 b55) (neg2 b26) (neg2 b57) b15 (neg2 b78) b4 (neg2 b79) b101 b135 b138 b104 b121 b118
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b59 : ¬ v 59 := u4x0 (d1825 v h) (neg2 b94) (neg2 b91) (neg2 b63)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b44 : ¬ v 44 := u4x2 h.g2.c367 (neg2 b26) (neg2 b28) (neg2 b46)
  have b100 : ¬ v 100 := u2x0 h.g4.c583 b59
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b117 : ¬ v 117 := u3x0 h.g5.c715 (neg2 b63) b44
  have b134 : v 134 := u8x5 (d1805 v h) (neg2 b78) b135 b101 b118 b4 b117 b100
  have b20 : v 20 := u3x2 h.g6.c837 (neg2 b134) (neg2 b55)
  have b21 : v 21 := u7x0 (d2221 v h) (neg2 b55) b15 (neg2 b79) b138 b104 b121
  have b45 : ¬ v 45 := u4x2 h.g2.c326 (neg2 b21) (neg2 b23) (neg2 b47)
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  have b120 : ¬ v 120 := u3x0 h.g5.c740 (neg2 b63) b45
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2223 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 13 ∨ ¬ v 3 ∨ ¬ v 52 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b8 : v 8 := u4x0 (d1624 v h) (neg2 b78) (neg2 b52) b91
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  exact u4x4 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b13) (neg2 b16)

theorem d2224 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 95 ∨ ¬ v 13 ∨ ¬ v 3 ∨ ¬ v 52 ∨ ¬ v 78 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b17 : ¬ v 17 := u4x3 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b13)
  exact u3x3 h.g4.c552 (neg2 b96) (neg2 b79) b17

theorem d2225 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 90 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b85 : ¬ v 85 := u10x0 (d2216 v h) b4 (neg2 b90) b138 b104 b121 (neg2 b75) b92 b86 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b14 : v 14 := u4x2 (d1889 v h) (neg2 b79) b85 b4
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b51 : ¬ v 51 := u6x3 (d2110 v h) b4 (neg2 b78) b118 b101 b135
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b15 : ¬ v 15 := u10x0 (d2217 v h) (neg2 b6) (neg2 b78) (neg2 b14) b4 (neg2 b79) (neg2 b75) b92 b86 (neg2 b1)
  have b53 : ¬ v 53 := u6x1 (d1260 v h) b15 (neg2 b79) b121 b138 b104
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b91 : v 91 := u7x0 (d2223 v h) (neg2 b13) (neg2 b3) (neg2 b52) (neg2 b78) (neg2 b79) b92
  have b94 : v 94 := u7x0 (d2224 v h) b95 (neg2 b13) (neg2 b3) (neg2 b52) (neg2 b78) (neg2 b79)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b26 : ¬ v 26 := u13x1 (d2222 v h) (neg2 b91) (neg2 b94) b15 (neg2 b78) b4 (neg2 b79) b101 b135 b138 b104 b121 b118
  exact u7x7 (d1803 v h) b26 (neg2 b57) b135 b118 b4 b101 b86

theorem d2226 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 91 ∨ ¬ v 85 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  exact u5x5 (d2075 v h) (neg2 b91) (neg2 b4) (neg2 b57) (neg2 b26) (neg2 b51)

theorem d2227 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 57 ∨ ¬ v 15 ∨ ¬ v 90 ∨ ¬ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b27 : ¬ v 27 := u4x3 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  exact u3x3 h.g3.c503 (neg2 b90) (neg2 b81) b27

theorem d2228 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 15 ∨ ¬ v 85 ∨ ¬ v 4 ∨ ¬ v 90 ∨ ¬ v 75 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b57 : ¬ v 57 := u4x0 (d2226 v h) (neg2 b91) (neg2 b85) (neg2 b4)
  have b54 : ¬ v 54 := u6x0 (d2227 v h) b57 (neg2 b15) (neg2 b90) (neg2 b75) (neg2 b1)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  exact u5x5 (d2082 v h) (neg2 b91) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)

theorem d2229 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 26 ∨ ¬ v 21 ∨ ¬ v 15 ∨ ¬ v 85 ∨ ¬ v 4 ∨ ¬ v 90 ∨ ¬ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b20 : ¬ v 20 := u4x2 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b21)
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b13 : ¬ v 13 := u4x0 h.g1.c197 (neg2 b15) (neg2 b19) (neg2 b21)
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b53 : v 53 := u2x0 h.g2.c423 b54
  exact u5x5 (d2102 v h) (neg2 b94) (neg2 b4) (neg2 b14) (neg2 b53) (neg2 b51)

theorem d2230 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 80 ∨ ¬ v 15 ∨ ¬ v 85 ∨ ¬ v 4 ∨ ¬ v 90 ∨ ¬ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b14 : ¬ v 14 := u9x0 (d2229 v h) (neg2 b26) (neg2 b21) (neg2 b15) (neg2 b85) (neg2 b4) (neg2 b90) (neg2 b75) (neg2 b1)
  have b53 : ¬ v 53 := u3x1 h.g3.c460 (neg2 b85) b14
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b19 : ¬ v 19 := u4x2 h.g1.c197 (neg2 b13) (neg2 b15) (neg2 b21)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b81 : ¬ v 81 := u5x2 (d1843 v h) (neg2 b90) (neg2 b80) (neg2 b26) (neg2 b20)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b10 : ¬ v 10 := u5x1 (d2076 v h) (neg2 b55) (neg2 b94) (neg2 b85) (neg2 b4)
  exact u3x3 h.g4.c535 (neg2 b94) (neg2 b51) b10

theorem d2231 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 85 ∨ ¬ v 4 ∨ ¬ v 90 ∨ ¬ v 75 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b91 : ¬ v 91 := u8x0 (d2228 v h) (neg2 b15) (neg2 b85) (neg2 b4) (neg2 b90) (neg2 b75) b86 (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b26 : ¬ v 26 := u8x0 (d2230 v h) (neg2 b80) (neg2 b15) (neg2 b85) (neg2 b4) (neg2 b90) (neg2 b75) (neg2 b1)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b54 : ¬ v 54 := u6x0 (d2227 v h) b57 (neg2 b15) (neg2 b90) (neg2 b75) (neg2 b1)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b20 : ¬ v 20 := u4x2 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b21)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b17 : ¬ v 17 := u4x1 h.g1.c206 (neg2 b15) (neg2 b21) (neg2 b23)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u3x3 h.g4.c552 (neg2 b96) (neg2 b79) b17

theorem d2232 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 15 ∨ ¬ v 85 ∨ ¬ v 4 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b21 : v 21 := u7x0 (d2221 v h) (neg2 b55) b15 (neg2 b79) b138 b104 b121
  exact u4x4 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20) (neg2 b21)

theorem d2233 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 15 ∨ ¬ v 85 ∨ ¬ v 4 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b27 : ¬ v 27 := u4x3 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26)
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2234 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 90 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : v 4 := u9x0 (d2225 v h) (neg2 b90) b138 b104 b121 (neg2 b75) b92 b86 (neg2 b1)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b15 : ¬ v 15 := u8x0 (d2231 v h) (neg2 b85) (neg2 b4) (neg2 b90) (neg2 b75) b92 b86 (neg2 b1)
  have b53 : ¬ v 53 := u6x1 (d1260 v h) b15 (neg2 b79) b121 b138 b104
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b55 : ¬ v 55 := u8x0 (d2232 v h) b15 (neg2 b85) (neg2 b4) (neg2 b79) b138 b104 b121
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b57 : ¬ v 57 := u8x0 (d2233 v h) b15 (neg2 b85) (neg2 b4) (neg2 b79) b138 b104 b121
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  exact u4x4 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b19) (neg2 b23)

theorem d2235 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 14 ∨ ¬ v 78 ∨ ¬ v 4 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b10 : v 10 := u3x2 h.g4.c551 (neg2 b96) (neg2 b78)
  exact u4x4 h.g0.c113 (neg2 b4) (neg2 b10) (neg2 b14) (neg2 b17)

theorem d2236 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 94 ∨ ¬ v 51 ∨ v 15 ∨ ¬ v 6 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u7x0 (d2221 v h) (neg2 b55) b15 (neg2 b79) b138 b104 b121
  exact u5x5 (d2029 v h) (neg2 b94) (neg2 b21) (neg2 b55) (neg2 b51) (neg2 b6)

theorem d2237 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 92 ∨ v 5 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b4 : v 4 := u9x0 (d2225 v h) (neg2 b90) b138 b104 b121 (neg2 b75) b92 b86 (neg2 b1)
  have b85 : ¬ v 85 := u9x0 (d2234 v h) (neg2 b90) b138 b104 b121 (neg2 b75) b92 b86 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b53 : ¬ v 53 := u6x1 (d1260 v h) b15 (neg2 b79) b121 b138 b104
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b52 : ¬ v 52 := u5x2 (d1653 v h) (neg2 b75) (neg2 b14) (neg2 b54) (neg2 b4)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b96 : ¬ v 96 := u5x0 (d2235 v h) (neg2 b14) (neg2 b78) (neg2 b4) (neg2 b79)
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b55 : ¬ v 55 := u9x0 (d2236 v h) (neg2 b94) (neg2 b51) b15 (neg2 b6) (neg2 b79) b138 b104 b121
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : ¬ v 80 := u5x3 (d1744 v h) (neg2 b87) (neg2 b19) (neg2 b13) (neg2 b79)
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2238 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 87 ∨ v 103 ∨ v 120 ∨ v 137 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b8 : v 8 := u3x2 h.g3.c526 (neg2 b93) (neg2 b78)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  have b54 : ¬ v 54 := u8x1 (d2033 v h) (neg2 b90) (neg2 b20) (neg2 b80) b103 b120 b137 (neg2 b14)
  have b13 : ¬ v 13 := u4x2 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b16)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  exact u4x4 (d1697 v h) b13 (neg2 b79) (neg2 b53) b75

theorem d2239 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 89 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  exact u4x4 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d2240 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 74 ∨ ¬ v 87 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 49 ∨ v 75 ∨ v 92 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b85 : ¬ v 85 := u3x0 h.g3.c459 (neg2 b49) b2
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b52 : ¬ v 52 := u8x1 (d1218 v h) b4 b117 b100 b134 b119 b136 b102
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b91 : ¬ v 91 := u5x0 (d1959 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b94 : ¬ v 94 := u5x0 (d2034 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b26 : v 26 := u5x1 (d2041 v h) (neg2 b87) b94 (neg2 b51) b4
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b90 : ¬ v 90 := u9x0 (d2238 v h) (neg2 b20) (neg2 b93) (neg2 b3) (neg2 b87) b103 b120 b137 b75
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b14 : v 14 := u5x0 (d1790 v h) (neg2 b51) (neg2 b54) (neg2 b78) b4
  have b15 : ¬ v 15 := u6x0 (d2239 v h) (neg2 b14) (neg2 b89) (neg2 b20) (neg2 b26) (neg2 b74)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  have b81 : ¬ v 81 := u5x3 (d1648 v h) b27 b15 (neg2 b89) (neg2 b54)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2241 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 4 ∨ ¬ v 74 ∨ ¬ v 87 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 49 ∨ v 75 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b54 : ¬ v 54 := u8x7 (d1123 v h) b15 b139 b122 b120 b105 b103 b137
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b51 : ¬ v 51 := u5x4 (d1687 v h) (neg2 b74) (neg2 b14) (neg2 b4) (neg2 b53)
  have b91 : ¬ v 91 := u5x0 (d2144 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b8 : v 8 := u4x0 (d1624 v h) (neg2 b78) (neg2 b52) b91
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  exact u4x4 h.g0.c112 (neg2 b4) (neg2 b8) (neg2 b14) (neg2 b16)

theorem d2243 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 1 ∨ ¬ v 74 ∨ ¬ v 87 ∨ ¬ v 4 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u8x1 (d2142 v h) (neg2 b91) (neg2 b89) (neg2 b74) (neg2 b87) (neg2 b4) (neg2 b49) (neg2 b1)
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  exact u5x5 (d1959 v h) (neg2 b91) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)

theorem d2244 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 89 ∨ ¬ v 4 ∨ ¬ v 78 ∨ ¬ v 74 ∨ ¬ v 49 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b94 : ¬ v 94 := u5x0 (d2034 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b19 : ¬ v 19 := u4x2 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b10 : ¬ v 10 := u4x1 h.g0.c128 (neg2 b4) (neg2 b20) (neg2 b23)
  have b17 : ¬ v 17 := u4x1 h.g1.c206 (neg2 b15) (neg2 b21) (neg2 b23)
  have b96 : ¬ v 96 := u3x0 h.g4.c551 (neg2 b78) b10
  have b95 : ¬ v 95 := u3x0 h.g4.c544 (neg2 b54) b17
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2245 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 89 ∨ ¬ v 4 ∨ ¬ v 78 ∨ ¬ v 74 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 49 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b51 : ¬ v 51 := u10x0 (d2244 v h) (neg2 b15) (neg2 b20) (neg2 b80) (neg2 b89) (neg2 b4) (neg2 b78) (neg2 b74) (neg2 b49) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b21 : ¬ v 21 := u4x3 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b94 : ¬ v 94 := u5x0 (d1559 v h) (neg2 b55) (neg2 b74) (neg2 b1) (neg2 b49)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b17 : ¬ v 17 := u4x3 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b15)
  have b23 : ¬ v 23 := u4x3 h.g0.c128 (neg2 b4) (neg2 b10) (neg2 b20)
  have b95 : ¬ v 95 := u3x0 h.g4.c544 (neg2 b54) b17
  have b96 : ¬ v 96 := u3x0 h.g4.c553 (neg2 b80) b23
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2246 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 5 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b75 : ¬ v 75 := u6x0 (d2237 v h) b92 b5 b86 b88 (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b77 : ¬ v 77 := u4x2 (d956 v h) b2 b86 (neg2 b49)
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b85 : ¬ v 85 := u3x0 h.g3.c459 (neg2 b49) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b4 : v 4 := u11x0 (d2240 v h) (neg2 b74) (neg2 b87) b103 b120 b137 (neg2 b49) b75 b92 b88 (neg2 b1)
  have b90 : ¬ v 90 := u11x0 (d2241 v h) (neg2 b4) (neg2 b74) (neg2 b87) b103 b120 b137 (neg2 b49) b75 b92 (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b91 : ¬ v 91 := u7x0 (d2243 v h) (neg2 b89) (neg2 b1) (neg2 b74) (neg2 b87) (neg2 b4) (neg2 b49)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b15 : ¬ v 15 := u12x0 (d2245 v h) (neg2 b20) (neg2 b80) (neg2 b89) (neg2 b4) (neg2 b78) (neg2 b74) b103 b120 b137 (neg2 b49) (neg2 b1)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b6 : v 6 := u8x6 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b137
  exact u4x4 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20) (neg2 b21)

theorem d2248 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 44 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g1.c263 (neg2 b14) (neg2 b17) (neg2 b44) (neg2 b47)

theorem d2249 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 136 ∨ ¬ v 15 ∨ ¬ v 51 ∨ ¬ v 90 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b83 : ¬ v 83 := u4x0 (d1261 v h) (neg2 b15) (neg2 b90) (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b26 : ¬ v 26 := u4x2 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b27)
  have b102 : v 102 := u8x3 (d1134 v h) b4 b119 b136 b118 b101 b135 (neg2 b51)
  exact u3x3 h.g4.c604 (neg2 b102) (neg2 b81) b26

theorem d2250 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 75 ∨ ¬ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  exact u4x4 h.g0.c18 (neg2 b1) (neg2 b7) (neg2 b13) (neg2 b16)

theorem d2251 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 15 ∨ ¬ v 53 ∨ ¬ v 90 ∨ v 95 ∨ ¬ v 63 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b94 : ¬ v 94 := u5x0 (d2248 v h) (neg2 b53) (neg2 b14) (neg2 b44) (neg2 b63)
  have b45 : ¬ v 45 := u4x3 h.g1.c261 (neg2 b14) (neg2 b15) (neg2 b44)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b84 : ¬ v 84 := u3x1 h.g3.c506 (neg2 b90) b45
  have b136 : v 136 := u9x1 (d2249 v h) (neg2 b96) (neg2 b15) (neg2 b51) (neg2 b90) b101 b135 b118 b4
  exact u2x2 h.g6.c849 (neg2 b136) b84

theorem d2252 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 4 ∨ v 5 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : v 92 := u5x0 (d2246 v h) b5 b86 b88 (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b64 : ¬ v 64 := u4x0 (d2112 v h) (neg2 b92) (neg2 b75) (neg2 b1)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b54 : ¬ v 54 := u4x0 (d2250 v h) (neg2 b75) (neg2 b92) (neg2 b1)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b85 : ¬ v 85 := u10x0 (d2251 v h) (neg2 b15) (neg2 b53) (neg2 b90) b95 (neg2 b63) b101 b135 b118 b4
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b51 : ¬ v 51 := u6x3 (d2110 v h) b4 (neg2 b78) b118 b101 b135
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  exact u4x4 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3) (neg2 b8)

theorem d2253 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 6 ∨ ¬ v 90 ∨ ¬ v 26 ∨ v 94 ∨ ¬ v 3 ∨ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : ¬ v 13 := u4x2 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b15)
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b53 : ¬ v 53 := u4x2 (d1697 v h) b13 (neg2 b79) b75
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b28 : ¬ v 28 := u4x3 h.g1.c217 (neg2 b14) (neg2 b16) (neg2 b26)
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  exact u3x3 h.g3.c520 (neg2 b92) (neg2 b58) b28

theorem d2254 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 78 ∨ v 134 ∨ v 117 ∨ v 100 ∨ v 4 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  exact u8x8 (d1805 v h) (neg2 b78) b135 b101 b118 b4 b134 b117 b100

theorem d2255 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 13 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b10 : v 10 := u3x2 h.g4.c551 (neg2 b96) (neg2 b78)
  exact u4x4 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b13) (neg2 b17)

theorem d2256 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 58 ∨ ¬ v 26 ∨ ¬ v 78 ∨ v 134 ∨ v 117 ∨ v 100 ∨ v 4 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b60 : v 60 := u2x1 h.g5.c616 (neg2 b104)
  have b21 : v 21 := u3x2 h.g5.c620 (neg2 b104) (neg2 b56)
  have b27 : v 27 := u3x2 h.g5.c621 (neg2 b104) (neg2 b58)
  have b118 : ¬ v 118 := u5x1 (d1700 v h) (neg2 b60) (neg2 b26) (neg2 b58) (neg2 b92)
  have b32 : ¬ v 32 := u5x3 (d1301 v h) (neg2 b92) (neg2 b26) (neg2 b58) (neg2 b60)
  have b20 : ¬ v 20 := u4x0 h.g1.c276 (neg2 b21) (neg2 b26) (neg2 b27)
  have b135 : ¬ v 135 := u3x0 h.g6.c847 (neg2 b60) b32
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  exact u8x8 (d1805 v h) (neg2 b78) b135 b101 b118 b4 b134 b117 b100

theorem d2257 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 51 ∨ ¬ v 78 ∨ v 4 ∨ ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  exact u6x6 (d2110 v h) b4 (neg2 b78) b118 (neg2 b51) b101 b135

theorem d2258 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 95 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b41 : v 41 := u3x2 h.g4.c547 (neg2 b95) (neg2 b62)
  exact u4x4 (d1710 v h) (neg2 b62) (neg2 b41) (neg2 b95) (neg2 b92)

theorem d2259 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 94 ∨ ¬ v 78 ∨ ¬ v 74 ∨ v 134 ∨ v 117 ∨ v 100 ∨ v 85 ∨ v 103 ∨ v 120 ∨ v 137 ∨ v 75 ∨ v 4 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b52 : ¬ v 52 := u8x1 (d1218 v h) b4 b117 b100 b134 b119 b136 b102
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b20 : v 20 := u5x0 (d2257 v h) (neg2 b51) (neg2 b78) b4 (neg2 b56)
  have b26 : v 26 := u6x0 (d2042 v h) b94 (neg2 b92) (neg2 b51) b85 b4
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b14 : v 14 := u4x2 (d1889 v h) (neg2 b79) b85 b4
  have b15 : ¬ v 15 := u9x0 (d2253 v h) (neg2 b14) (neg2 b6) (neg2 b90) (neg2 b26) b94 (neg2 b3) b75 (neg2 b92)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b54 : ¬ v 54 := u8x7 (d1123 v h) b15 b139 b122 b120 b105 b103 b137
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b96 : ¬ v 96 := u5x0 (d2255 v h) (neg2 b13) (neg2 b79) (neg2 b3) (neg2 b78)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b104 : ¬ v 104 := u9x0 (d2256 v h) (neg2 b58) (neg2 b26) (neg2 b78) b134 b117 b100 b4 (neg2 b92)
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b121 : ¬ v 121 := u2x0 h.g5.c741 b62
  have b138 : v 138 := u8x2 (d1082 v h) (neg2 b79) b121 b104 b120 b103 b15 b137
  have b21 : v 21 := u3x2 h.g6.c870 (neg2 b138) (neg2 b56)
  have b27 : v 27 := u3x2 h.g6.c871 (neg2 b138) (neg2 b58)
  exact u4x4 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d2260 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 5 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : v 92 := u5x0 (d2246 v h) b5 b86 b88 (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b75 : ¬ v 75 := u6x0 (d2252 v h) b4 b5 b86 b88 (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b77 : ¬ v 77 := u4x2 (d956 v h) b2 b86 (neg2 b49)
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b85 : ¬ v 85 := u3x0 h.g3.c459 (neg2 b49) b2
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b52 : ¬ v 52 := u8x1 (d1218 v h) b4 b117 b100 b134 b119 b136 b102
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b94 : ¬ v 94 := u5x0 (d2034 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b26 : v 26 := u6x0 (d2042 v h) b94 (neg2 b92) (neg2 b51) b85 b4
  have b20 : v 20 := u5x0 (d2257 v h) (neg2 b51) (neg2 b78) b4 (neg2 b56)
  have b90 : ¬ v 90 := u14x0 (d2259 v h) b94 (neg2 b78) (neg2 b74) b134 b117 b100 b85 b103 b120 b137 b75 b4 (neg2 b92)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b58 : ¬ v 58 := u5x2 (d1597 v h) (neg2 b89) (neg2 b26) (neg2 b20) (neg2 b56)
  have b14 : v 14 := u5x0 (d1790 v h) (neg2 b51) (neg2 b54) (neg2 b78) b4
  have b15 : ¬ v 15 := u4x1 h.g1.c201 (neg2 b14) (neg2 b20) (neg2 b21)
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b81 : ¬ v 81 := u5x3 (d1648 v h) b27 b15 (neg2 b89) (neg2 b54)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2261 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 5 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u5x0 (d2260 v h) b5 b86 b88 (neg2 b1)
  have b92 : v 92 := u5x0 (d2246 v h) b5 b86 b88 (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b49 : ¬ v 49 := u3x1 h.g3.c459 (neg2 b85) b2
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b75 : v 75 := u4x2 (d2032 v h) b49 b88 b5
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b54 : ¬ v 54 := u4x0 (d2250 v h) (neg2 b75) (neg2 b92) (neg2 b1)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b94 : ¬ v 94 := u5x0 (d2102 v h) (neg2 b4) (neg2 b14) (neg2 b53) (neg2 b51)
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b26 : ¬ v 26 := u4x2 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b27)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  exact u4x4 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b25) (neg2 b28)

theorem d2262 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ ¬ v 92 ∨ v 5 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b54 : ¬ v 54 := u4x0 (d2250 v h) (neg2 b75) (neg2 b92) (neg2 b1)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  exact u4x4 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14) (neg2 b15)

theorem d2263 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 49 ∨ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ ¬ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b96 : ¬ v 96 := u5x0 (d2235 v h) (neg2 b14) (neg2 b78) (neg2 b4) (neg2 b79)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b54 : ¬ v 54 := u8x7 (d1123 v h) b15 b139 b122 b120 b105 b103 b137
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b51 : ¬ v 51 := u9x4 (d1688 v h) (neg2 b14) (neg2 b4) (neg2 b78) (neg2 b53) b75 (neg2 b49) b89 b86
  have b94 : ¬ v 94 := u5x1 (d2183 v h) (neg2 b53) (neg2 b74) (neg2 b49) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b64 : ¬ v 64 := u4x3 (d1505 v h) (neg2 b95) (neg2 b92) (neg2 b52)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b21 : ¬ v 21 := u4x2 h.g0.c131 (neg2 b6) (neg2 b10) (neg2 b23)
  have b121 : ¬ v 121 := u2x0 h.g5.c741 b62
  have b104 : v 104 := u6x5 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138
  exact u3x3 h.g5.c620 (neg2 b104) (neg2 b56) b21

theorem d2264 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 15 ∨ ¬ v 89 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g1.c265 (neg2 b15) (neg2 b16) (neg2 b45) (neg2 b46)

theorem d2265 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 3 ∨ ¬ v 89 ∨ v 134 ∨ v 117 ∨ v 100 ∨ ¬ v 74 ∨ ¬ v 87 ∨ ¬ v 4 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u4x0 (d1953 v h) (neg2 b15) (neg2 b92) (neg2 b89)
  have b62 : ¬ v 62 := u4x0 (d1954 v h) (neg2 b15) (neg2 b92) (neg2 b89)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b101 : ¬ v 101 := u2x0 h.g4.c591 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b118 : ¬ v 118 := u2x0 h.g5.c716 b62
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b32 : ¬ v 32 := u4x3 h.g1.c151 (neg2 b3) (neg2 b4) (neg2 b31)
  have b38 : ¬ v 38 := u4x3 h.g1.c166 (neg2 b3) (neg2 b4) (neg2 b37)
  have b82 : ¬ v 82 := u3x1 h.g3.c479 (neg2 b87) b32
  have b83 : ¬ v 83 := u3x1 h.g3.c480 (neg2 b87) b38
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b68 : ¬ v 68 := u4x0 h.g4.c582 b100 b101 b102
  have b69 : ¬ v 69 := u4x0 h.g5.c707 b117 b118 b119
  have b70 : v 70 := u3x2 h.g2.c430 b68 b69
  have b64 : ¬ v 64 := u4x0 (d2264 v h) (neg2 b15) (neg2 b89) (neg2 b92)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b136 : v 136 := u4x3 h.g6.c832 (neg2 b70) b134 b135
  have b44 : ¬ v 44 := u4x3 h.g1.c181 (neg2 b3) (neg2 b4) (neg2 b43)
  have b84 : v 84 := u2x1 h.g6.c849 (neg2 b136)
  exact u3x3 h.g3.c481 (neg2 b87) (neg2 b84) b44

theorem d2266 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 58 ∨ ¬ v 89 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u5x5 (d1718 v h) (neg2 b89) (neg2 b46) (neg2 b64) (neg2 b28) (neg2 b58)

theorem d2267 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 89 ∨ v 90 ∨ ¬ v 74 ∨ ¬ v 49 ∨ ¬ v 87 ∨ ¬ v 4 ∨ ¬ v 92 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b94 : ¬ v 94 := u5x0 (d2034 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b15 : ¬ v 15 := u10x0 (d2265 v h) (neg2 b3) (neg2 b89) b134 b117 b100 (neg2 b74) (neg2 b87) (neg2 b4) (neg2 b92)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b6 : v 6 := u7x0 (d1103 v h) b104 b138 b121 (neg2 b51) (neg2 b78) b137
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b81 : ¬ v 81 := u7x0 (d2131 v h) (neg2 b89) (neg2 b54) b15 (neg2 b6) (neg2 b87) (neg2 b4)
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b38 : ¬ v 38 := u4x3 h.g1.c166 (neg2 b3) (neg2 b4) (neg2 b37)
  have b83 : ¬ v 83 := u3x1 h.g3.c480 (neg2 b87) b38
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b69 : ¬ v 69 := u4x0 h.g5.c707 b117 b118 b119
  have b64 : ¬ v 64 := u4x0 (d2266 v h) (neg2 b58) (neg2 b89) (neg2 b92)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b44 : ¬ v 44 := u4x3 h.g1.c181 (neg2 b3) (neg2 b4) (neg2 b43)
  have b84 : ¬ v 84 := u3x1 h.g3.c481 (neg2 b87) b44
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b70 : ¬ v 70 := u4x0 h.g6.c832 b134 b135 b136
  have b105 : v 105 := u7x1 (d1427 v h) b139 b122 b5 b103 b90 b15
  have b68 : v 68 := u3x0 h.g2.c430 b69 b70
  have b82 : v 82 := u2x1 h.g5.c624 (neg2 b105)
  have b102 : v 102 := u4x3 h.g4.c582 (neg2 b68) b100 b101
  have b32 : v 32 := u3x2 h.g3.c479 (neg2 b87) (neg2 b82)
  have b33 : ¬ v 33 := u9x2 (d1429 v h) (neg2 b87) (neg2 b102) b138 b104 b121 b120 b137 b103
  have b31 : ¬ v 31 := u4x2 h.g1.c151 (neg2 b3) (neg2 b4) (neg2 b32)
  have b60 : ¬ v 60 := u3x1 h.g3.c496 (neg2 b89) b33
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  exact u2x2 h.g2.c426 b59 b60

theorem d2268 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 52 ∨ ¬ v 89 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u5x5 (d1741 v h) (neg2 b89) (neg2 b52) (neg2 b8) (neg2 b46) (neg2 b64)

theorem d2269 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b92 : v 92 := u5x0 (d2246 v h) b5 b86 b88 (neg2 b1)
  have b4 : v 4 := u5x0 (d2260 v h) b5 b86 b88 (neg2 b1)
  have b85 : ¬ v 85 := u5x0 (d2261 v h) b5 b86 b88 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b75 : ¬ v 75 := u7x0 (d2262 v h) (neg2 b87) (neg2 b4) (neg2 b92) b5 b88 (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b90 : ¬ v 90 := u11x0 (d2263 v h) b103 b120 b137 (neg2 b49) b75 (neg2 b87) (neg2 b4) (neg2 b92) b86 (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b51 : ¬ v 51 := u10x0 (d2267 v h) (neg2 b89) b90 (neg2 b74) (neg2 b49) (neg2 b87) (neg2 b4) (neg2 b92) b5 (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b58 : ¬ v 58 := u5x0 (d2181 v h) (neg2 b89) (neg2 b6) (neg2 b8) (neg2 b92)
  have b15 : ¬ v 15 := u4x2 h.g0.c115 (neg2 b6) (neg2 b8) (neg2 b16)
  have b81 : ¬ v 81 := u7x0 (d2131 v h) (neg2 b89) (neg2 b54) b15 (neg2 b6) (neg2 b87) (neg2 b4)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b64 : ¬ v 64 := u4x0 (d2268 v h) (neg2 b52) (neg2 b89) (neg2 b92)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b43 : ¬ v 43 := u5x2 (d1656 v h) (neg2 b94) (neg2 b1) (neg2 b63) (neg2 b49)
  exact u3x3 h.g2.c440 (neg2 b74) (neg2 b63) b43

theorem d2270 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 90 ∨ v 92 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b94 : ¬ v 94 := u10x1 (d2207 v h) (neg2 b15) (neg2 b85) b4 (neg2 b90) b101 b135 b118 (neg2 b75) b92
  exact u8x8 (d2213 v h) (neg2 b15) b94 (neg2 b85) b4 (neg2 b90) (neg2 b75) b92 (neg2 b1)

theorem d2271 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 94 ∨ ¬ v 14 ∨ v 134 ∨ v 117 ∨ v 100 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 90 ∨ v 92 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b91 : ¬ v 91 := u4x0 (d2089 v h) (neg2 b94) (neg2 b53) (neg2 b51)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u8x0 (d1774 v h) b100 b134 b117 b118 b101 b135 (neg2 b80)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b23 : ¬ v 23 := u4x3 h.g1.c203 (neg2 b14) (neg2 b17) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b21)
  have b55 : ¬ v 55 := u3x1 h.g4.c537 (neg2 b94) b23
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  exact u2x2 h.g2.c424 b55 b56

theorem d2272 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 15 ∨ ¬ v 75 ∨ ¬ v 90 ∨ v 92 ∨ v 4 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u9x9 (d2225 v h) b4 (neg2 b90) b138 b104 b121 (neg2 b75) b92 b86 (neg2 b1)

theorem d2273 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 57 ∨ ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  exact u5x5 (d1972 v h) (neg2 b57) (neg2 b16) (neg2 b91) (neg2 b14) (neg2 b85)

theorem d2274 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 90 ∨ v 92 ∨ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b15 : ¬ v 15 := u7x0 (d2270 v h) (neg2 b85) (neg2 b75) (neg2 b90) b92 b4 (neg2 b1)
  have b54 : ¬ v 54 := u8x0 (d2272 v h) b15 (neg2 b75) (neg2 b90) b92 b4 b86 (neg2 b1)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  have b91 : ¬ v 91 := u5x0 (d2273 v h) (neg2 b57) (neg2 b53) (neg2 b14) (neg2 b85)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u8x0 (d1774 v h) b100 b134 b117 b118 b101 b135 (neg2 b80)
  exact u5x5 (d1843 v h) (neg2 b90) (neg2 b80) (neg2 b81) (neg2 b26) (neg2 b20)

theorem d2275 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 95 ∨ ¬ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u4x4 h.g0.c64 (neg2 b1) (neg2 b9) (neg2 b31) (neg2 b35)

theorem d2276 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 75 ∨ ¬ v 90 ∨ v 92 ∨ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b60 : ¬ v 60 := u4x0 (d2275 v h) (neg2 b95) (neg2 b75) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b138 : v 138 := u9x2 (d2225 v h) b4 (neg2 b90) b104 b121 (neg2 b75) b92 b86 (neg2 b1)
  exact u3x3 h.g6.c871 (neg2 b138) (neg2 b58) b27

theorem d2277 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 90 ∨ v 92 ∨ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b95 : ¬ v 95 := u8x0 (d2276 v h) (neg2 b75) (neg2 b90) b92 b4 (neg2 b5) b86 (neg2 b1)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b15 : ¬ v 15 := u7x0 (d2270 v h) (neg2 b85) (neg2 b75) (neg2 b90) b92 b4 (neg2 b1)
  have b81 : ¬ v 81 := u9x0 (d2274 v h) (neg2 b85) (neg2 b75) (neg2 b90) b92 b4 (neg2 b5) b86 (neg2 b1)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b54 : ¬ v 54 := u8x0 (d2272 v h) b15 (neg2 b75) (neg2 b90) b92 b4 b86 (neg2 b1)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  exact u12x12 (d2271 v h) (neg2 b53) (neg2 b94) (neg2 b14) b134 b117 b100 (neg2 b51) (neg2 b75) (neg2 b90) b92 (neg2 b5) (neg2 b1)

theorem d2278 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 90 ∨ v 92 ∨ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b85 : ¬ v 85 := u8x0 (d2277 v h) (neg2 b75) (neg2 b90) b92 b4 (neg2 b5) b86 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b51 : ¬ v 51 := u6x3 (d2110 v h) b4 (neg2 b78) b118 b101 b135
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  exact u3x3 h.g2.c442 (neg2 b75) (neg2 b52) b3

theorem d2279 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 75 ∨ v 4 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b49 : ¬ v 49 := u3x1 h.g3.c459 (neg2 b85) b2
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : ¬ v 77 := u6x5 (d1143 v h) b2 b4 (neg2 b50) b135 (neg2 b51)
  exact u2x2 h.g3.c449 (neg2 b76) b77

theorem d2280 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 92 ∨ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b75 : ¬ v 75 := u7x0 (d2278 v h) (neg2 b90) b92 b4 (neg2 b5) b86 (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2279 v h) b75 b4 b2
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b51 : ¬ v 51 := u3x1 h.g2.c434 (neg2 b74) b3
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b52 : v 52 := u2x1 h.g2.c422 b51
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d2282 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 75 ∨ ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  exact u4x4 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19) (neg2 b21)

theorem d2283 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 94 ∨ ¬ v 51 ∨ ¬ v 55 ∨ v 104 ∨ v 138 ∨ v 121 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  exact u9x9 (d2236 v h) (neg2 b55) (neg2 b94) (neg2 b51) b15 (neg2 b6) (neg2 b79) b138 b104 b121

theorem d2284 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 75 ∨ ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  exact u4x4 h.g0.c62 (neg2 b1) (neg2 b5) (neg2 b31) (neg2 b33)

theorem d2285 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 59 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g2.c293 (neg2 b20) (neg2 b23) (neg2 b32) (neg2 b35)

theorem d2286 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 89 ∨ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u5x0 (d2284 v h) (neg2 b75) (neg2 b89) (neg2 b5) (neg2 b1)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b56 : ¬ v 56 := u5x0 (d2282 v h) (neg2 b75) (neg2 b89) (neg2 b5) (neg2 b1)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b94 : ¬ v 94 := u4x0 (d2285 v h) (neg2 b85) (neg2 b59) (neg2 b55)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  have b21 : ¬ v 21 := u4x1 h.g1.c276 (neg2 b20) (neg2 b26) (neg2 b27)
  have b91 : v 91 := u6x2 (d1869 v h) b21 b121 b104 (neg2 b89) b138
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g2.c337 (neg2 b26) (neg2 b28) (neg2 b32) (neg2 b34)

theorem d2287 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 89 ∨ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b85 : ¬ v 85 := u7x0 (d2286 v h) (neg2 b75) (neg2 b89) b4 (neg2 b5) b86 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b51 : ¬ v 51 := u6x3 (d2110 v h) b4 (neg2 b78) b118 b101 b135
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d2288 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 4 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u4x0 (d2269 v h) b86 b88 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b90 : ¬ v 90 := u6x0 (d2280 v h) b92 b4 (neg2 b5) b86 (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b75 : ¬ v 75 := u6x0 (d2287 v h) (neg2 b89) b4 (neg2 b5) b86 (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2279 v h) b75 b4 b2
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b52 : ¬ v 52 := u8x1 (d1218 v h) b4 b117 b100 b134 b119 b136 b102
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  exact u11x11 (d2240 v h) b4 (neg2 b74) (neg2 b87) b103 b120 b137 (neg2 b49) b75 b92 b88 (neg2 b1)

theorem d2289 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 4 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : v 92 := u5x0 (d2288 v h) b4 b86 b88 (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b5 : v 5 := u4x0 (d2269 v h) b86 b88 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b64 : ¬ v 64 := u4x0 (d2112 v h) (neg2 b92) (neg2 b75) (neg2 b1)
  have b54 : ¬ v 54 := u4x0 (d2250 v h) (neg2 b75) (neg2 b92) (neg2 b1)
  have b89 : ¬ v 89 := u5x2 (d2282 v h) (neg2 b56) (neg2 b75) (neg2 b5) (neg2 b1)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b85 : ¬ v 85 := u10x0 (d2251 v h) (neg2 b15) (neg2 b53) (neg2 b90) b95 (neg2 b63) b101 b135 b118 b4
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b51 : ¬ v 51 := u6x3 (d2110 v h) b4 (neg2 b78) b118 b101 b135
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  exact u3x3 h.g2.c442 (neg2 b75) (neg2 b52) b3

theorem d2290 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u4x0 (d2269 v h) b86 b88 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b92 : v 92 := u5x0 (d2288 v h) b4 b86 b88 (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b75 : ¬ v 75 := u5x0 (d2289 v h) b4 b86 b88 (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2279 v h) b75 b4 b2
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b52 : ¬ v 52 := u8x1 (d1218 v h) b4 b117 b100 b134 b119 b136 b102
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b20 : v 20 := u5x0 (d2257 v h) (neg2 b51) (neg2 b78) b4 (neg2 b56)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b90 : ¬ v 90 := u3x0 h.g3.c501 (neg2 b78) b6
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b139 : ¬ v 139 := u3x0 h.g6.c876 (neg2 b78) b6
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b14 : v 14 := u5x1 (d2037 v h) (neg2 b54) (neg2 b51) b85 b4
  have b15 : v 15 := u8x0 (d1123 v h) b139 b122 b120 b105 b103 b137 (neg2 b54)
  exact u4x4 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20) (neg2 b21)

theorem d2291 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 90 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b91 : ¬ v 91 := u4x1 (d2226 v h) (neg2 b57) (neg2 b85) (neg2 b4)
  have b55 : ¬ v 55 := u5x0 (d2076 v h) (neg2 b10) (neg2 b94) (neg2 b85) (neg2 b4)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  exact u4x4 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19) (neg2 b21)

theorem d2292 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 14 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b23 : v 23 := u3x2 h.g4.c553 (neg2 b96) (neg2 b80)
  exact u4x4 h.g1.c203 (neg2 b14) (neg2 b17) (neg2 b20) (neg2 b23)

theorem d2293 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 85 ∨ ¬ v 90 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b60 : ¬ v 60 := u4x0 (d2275 v h) (neg2 b95) (neg2 b75) (neg2 b1)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  exact u9x9 (d2234 v h) (neg2 b85) (neg2 b90) b138 b104 b121 (neg2 b75) b92 b86 (neg2 b1)

theorem d2294 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 90 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b15 : ¬ v 15 := u8x0 (d2231 v h) (neg2 b85) (neg2 b4) (neg2 b90) (neg2 b75) b92 b86 (neg2 b1)
  have b94 : ¬ v 94 := u8x0 (d2291 v h) (neg2 b85) (neg2 b90) b92 (neg2 b75) (neg2 b4) (neg2 b5) (neg2 b1)
  have b95 : ¬ v 95 := u8x0 (d2293 v h) (neg2 b85) (neg2 b90) b92 (neg2 b75) (neg2 b5) b86 (neg2 b1)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b91 : ¬ v 91 := u4x1 (d2226 v h) (neg2 b57) (neg2 b85) (neg2 b4)
  have b6 : ¬ v 6 := u4x1 h.g1.c141 (neg2 b4) (neg2 b26) (neg2 b27)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  have b28 : v 28 := u3x2 h.g4.c528 (neg2 b93) (neg2 b81)
  have b14 : v 14 := u7x6 (d1887 v h) (neg2 b79) b86 b120 b103 b137 b15
  exact u4x4 h.g1.c217 (neg2 b14) (neg2 b16) (neg2 b26) (neg2 b28)

theorem d2295 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 51 ∨ v 15 ∨ ¬ v 6 ∨ ¬ v 87 ∨ ¬ v 79 ∨ v 92 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b53 : ¬ v 53 := u6x2 (d2090 v h) (neg2 b94) (neg2 b78) (neg2 b79) b92 (neg2 b51)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b55 : ¬ v 55 := u9x0 (d2236 v h) (neg2 b94) (neg2 b51) b15 (neg2 b6) (neg2 b79) b138 b104 b121
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : ¬ v 80 := u5x3 (d1744 v h) (neg2 b87) (neg2 b19) (neg2 b13) (neg2 b79)
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2296 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b85 : ¬ v 85 := u8x0 (d2294 v h) (neg2 b90) b92 (neg2 b75) (neg2 b4) (neg2 b5) b86 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b96 : ¬ v 96 := u5x0 (d2235 v h) (neg2 b14) (neg2 b78) (neg2 b4) (neg2 b79)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b116 : ¬ v 116 := u3x0 h.g5.c701 (neg2 b78) b3
  have b99 : ¬ v 99 := u3x0 h.g4.c576 (neg2 b78) b3
  have b133 : ¬ v 133 := u3x0 h.g6.c826 (neg2 b78) b3
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b94 : ¬ v 94 := u8x0 (d2295 v h) (neg2 b51) b15 (neg2 b6) (neg2 b87) (neg2 b79) b92 (neg2 b75)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b64 : ¬ v 64 := u4x0 (d2004 v h) (neg2 b95) (neg2 b75) (neg2 b1)
  have b60 : ¬ v 60 := u4x0 (d2275 v h) (neg2 b95) (neg2 b75) (neg2 b1)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25)
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b66 : v 66 := u3x1 h.g2.c429 b65 b67
  have b53 : ¬ v 53 := u8x1 (d1277 v h) b15 b122 b105 b121 b104 b139 b138
  have b115 : v 115 := u4x2 h.g5.c682 (neg2 b66) b114 b116
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g5.c694 (neg2 b115) (neg2 b54)
  exact u5x5 (d2084 v h) (neg2 b95) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)

theorem d2297 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 89 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b60 : ¬ v 60 := u5x0 (d2284 v h) (neg2 b75) (neg2 b89) (neg2 b5) (neg2 b1)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b56 : ¬ v 56 := u5x0 (d2282 v h) (neg2 b75) (neg2 b89) (neg2 b5) (neg2 b1)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b94 : ¬ v 94 := u4x0 (d2285 v h) (neg2 b85) (neg2 b59) (neg2 b55)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b91 : ¬ v 91 := u4x1 (d2226 v h) (neg2 b57) (neg2 b85) (neg2 b4)
  have b21 : ¬ v 21 := u4x1 h.g1.c276 (neg2 b20) (neg2 b26) (neg2 b27)
  exact u6x6 (d1869 v h) b21 b121 b91 b104 (neg2 b89) b138

theorem d2298 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 51 ∨ ¬ v 87 ∨ ¬ v 59 ∨ ¬ v 55 ∨ v 92 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b91 : ¬ v 91 := u4x1 (d2162 v h) (neg2 b94) (neg2 b51) (neg2 b59)
  have b20 : ¬ v 20 := u4x2 h.g0.c128 (neg2 b4) (neg2 b10) (neg2 b23)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : ¬ v 80 := u3x1 h.g3.c477 (neg2 b87) b20
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2299 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 87 ∨ v 95 ∨ v 15 ∨ v 104 ∨ ¬ v 59 ∨ ¬ v 55 ∨ ¬ v 89 ∨ v 92 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b94 : ¬ v 94 := u7x0 (d2298 v h) (neg2 b51) (neg2 b87) (neg2 b59) (neg2 b55) b92 (neg2 b4)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b6 : ¬ v 6 := u7x4 (d2131 v h) (neg2 b81) (neg2 b89) (neg2 b54) b15 (neg2 b87) (neg2 b4)
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  exact u7x7 (d1103 v h) b6 b104 b138 b121 (neg2 b51) (neg2 b78) b137

theorem d2300 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 75 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b4 : v 4 := u4x0 (d2290 v h) b86 b88 (neg2 b1)
  have b5 : v 5 := u4x0 (d2269 v h) b86 b88 (neg2 b1)
  have b90 : ¬ v 90 := u7x0 (d2296 v h) b92 (neg2 b75) (neg2 b4) (neg2 b5) b86 (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b56 : ¬ v 56 := u5x0 (d2282 v h) (neg2 b75) (neg2 b89) (neg2 b5) (neg2 b1)
  have b60 : ¬ v 60 := u5x0 (d2284 v h) (neg2 b75) (neg2 b89) (neg2 b5) (neg2 b1)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b85 : ¬ v 85 := u6x0 (d2297 v h) (neg2 b89) (neg2 b75) (neg2 b4) (neg2 b5) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b51 : ¬ v 51 := u10x0 (d2299 v h) (neg2 b87) b95 b15 b104 (neg2 b59) (neg2 b55) (neg2 b89) b92 (neg2 b4)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d2301 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : v 4 := u4x0 (d2290 v h) b86 b88 (neg2 b1)
  have b5 : v 5 := u4x0 (d2269 v h) b86 b88 (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b92 : v 92 := u5x0 (d2300 v h) (neg2 b75) b86 b88 (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b64 : ¬ v 64 := u4x0 (d2112 v h) (neg2 b92) (neg2 b75) (neg2 b1)
  have b54 : ¬ v 54 := u4x0 (d2250 v h) (neg2 b75) (neg2 b92) (neg2 b1)
  have b89 : ¬ v 89 := u5x2 (d2282 v h) (neg2 b56) (neg2 b75) (neg2 b5) (neg2 b1)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b6 : ¬ v 6 := u4x1 h.g0.c111 (neg2 b4) (neg2 b14) (neg2 b15)
  have b78 : ¬ v 78 := u3x1 h.g3.c501 (neg2 b90) b6
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b94 : ¬ v 94 := u5x0 (d2102 v h) (neg2 b4) (neg2 b14) (neg2 b53) (neg2 b51)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b26 : ¬ v 26 := u4x2 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  exact u2x2 h.g2.c425 b57 b58

theorem d2302 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 13 ∨ ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  exact u4x4 h.g0.c18 (neg2 b1) (neg2 b7) (neg2 b13) (neg2 b16)

theorem d2303 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 76 ∨ ¬ v 85 ∨ v 92 ∨ ¬ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b49 : ¬ v 49 := u3x1 h.g3.c459 (neg2 b85) b2
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b93 : ¬ v 93 := u5x0 (d2302 v h) (neg2 b13) (neg2 b79) (neg2 b77) (neg2 b1)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b53 : ¬ v 53 := u8x7 (d1619 v h) (neg2 b77) b2 (neg2 b91) b101 b118 b135 b86
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u8x8 (d2232 v h) (neg2 b55) b15 (neg2 b85) (neg2 b4) (neg2 b79) b138 b104 b121

theorem d2304 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 89 ∨ ¬ v 76 ∨ ¬ v 85 ∨ v 92 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b91 : ¬ v 91 := u4x1 (d2226 v h) (neg2 b57) (neg2 b85) (neg2 b4)
  have b55 : ¬ v 55 := u5x0 (d2076 v h) (neg2 b10) (neg2 b94) (neg2 b85) (neg2 b4)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  exact u4x4 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19) (neg2 b21)

theorem d2305 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 15 ∨ ¬ v 54 ∨ ¬ v 50 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  exact u4x4 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b15) (neg2 b17)

theorem d2306 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 89 ∨ ¬ v 76 ∨ ¬ v 85 ∨ v 92 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b91 : ¬ v 91 := u4x1 (d2226 v h) (neg2 b57) (neg2 b85) (neg2 b4)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  have b28 : v 28 := u3x2 h.g4.c528 (neg2 b93) (neg2 b81)
  exact u4x4 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b25) (neg2 b28)

theorem d2307 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 89 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b33) (neg2 b35)

theorem d2308 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 92 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u4x0 (d2301 v h) b86 b88 (neg2 b1)
  have b4 : v 4 := u4x0 (d2290 v h) b86 b88 (neg2 b1)
  have b5 : v 5 := u4x0 (d2269 v h) b86 b88 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b49 : ¬ v 49 := u3x1 h.g3.c459 (neg2 b85) b2
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b79 : ¬ v 79 := u8x0 (d2303 v h) (neg2 b76) (neg2 b85) b92 (neg2 b4) (neg2 b5) b86 (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b94 : ¬ v 94 := u8x0 (d2304 v h) (neg2 b89) (neg2 b76) (neg2 b85) b92 (neg2 b4) (neg2 b5) (neg2 b1)
  have b81 : ¬ v 81 := u8x0 (d2306 v h) (neg2 b89) (neg2 b76) (neg2 b85) b92 (neg2 b4) (neg2 b5) (neg2 b1)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b15 : ¬ v 15 := u5x1 (d2305 v h) (neg2 b95) (neg2 b54) (neg2 b50) (neg2 b5)
  have b121 : ¬ v 121 := u5x0 (d1110 v h) (neg2 b17) (neg2 b54) (neg2 b9) (neg2 b50)
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b91 : v 91 := u9x0 (d2164 v h) (neg2 b76) b138 b121 b104 (neg2 b89) (neg2 b5) b92 (neg2 b1)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b60 : ¬ v 60 := u5x0 (d2307 v h) (neg2 b9) (neg2 b95) (neg2 b89) (neg2 b5)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g1.c157 (neg2 b4) (neg2 b8) (neg2 b32) (neg2 b34)

theorem d2309 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 52 ∨ ¬ v 14 ∨ ¬ v 79 ∨ ¬ v 78 ∨ v 92 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b8 : v 8 := u4x0 (d1624 v h) (neg2 b78) (neg2 b52) b91
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  exact u4x4 h.g0.c112 (neg2 b4) (neg2 b8) (neg2 b14) (neg2 b16)

theorem d2310 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 87 ∨ v 92 ∨ v 75 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b51 : ¬ v 51 := u3x1 h.g2.c434 (neg2 b74) b3
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b91 : v 91 := u7x0 (d2309 v h) (neg2 b52) (neg2 b14) (neg2 b79) (neg2 b78) b92 (neg2 b4)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b54 : ¬ v 54 := u9x7 (d1555 v h) (neg2 b55) (neg2 b74) (neg2 b1) b105 b122 b139 b15 (neg2 b5)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  exact u5x5 (d2144 v h) (neg2 b91) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)

theorem d2312 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 89 ∨ ¬ v 74 ∨ ¬ v 78 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b15 : ¬ v 15 := u10x1 (d2244 v h) (neg2 b51) (neg2 b20) (neg2 b80) (neg2 b89) (neg2 b4) (neg2 b78) (neg2 b74) (neg2 b49) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  exact u7x7 (d1103 v h) b6 b104 b138 b121 (neg2 b51) (neg2 b78) b137

theorem d2313 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u4x0 (d2301 v h) b86 b88 (neg2 b1)
  have b4 : v 4 := u4x0 (d2290 v h) b86 b88 (neg2 b1)
  have b5 : v 5 := u4x0 (d2269 v h) b86 b88 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b85 : ¬ v 85 := u5x0 (d2308 v h) b92 b86 b88 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b90 : ¬ v 90 := u7x0 (d2310 v h) (neg2 b87) b92 b75 (neg2 b4) (neg2 b5) (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b91 : ¬ v 91 := u7x0 (d2243 v h) (neg2 b89) (neg2 b1) (neg2 b74) (neg2 b87) (neg2 b4) (neg2 b49)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b51 : ¬ v 51 := u9x0 (d2312 v h) (neg2 b20) (neg2 b80) (neg2 b89) (neg2 b74) (neg2 b78) (neg2 b4) (neg2 b5) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b21 : ¬ v 21 := u4x3 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b15 : v 15 := u9x6 (d1555 v h) (neg2 b55) (neg2 b74) (neg2 b1) b105 b122 b139 (neg2 b54) (neg2 b5)
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  exact u12x12 (d2245 v h) (neg2 b15) (neg2 b20) (neg2 b80) (neg2 b89) (neg2 b4) (neg2 b78) (neg2 b74) b103 b120 b137 (neg2 b49) (neg2 b1)

theorem d2314 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 13 ∨ ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b9 : v 9 := u3x2 h.g4.c550 (neg2 b96) (neg2 b77)
  exact u4x4 h.g0.c19 (neg2 b1) (neg2 b9) (neg2 b13) (neg2 b17)

theorem d2315 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 76 ∨ ¬ v 85 ∨ ¬ v 92 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b49 : ¬ v 49 := u3x1 h.g3.c459 (neg2 b85) b2
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b1) (neg2 b7) (neg2 b13)
  have b54 : ¬ v 54 := u3x1 h.g3.c519 (neg2 b92) b16
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b94 : ¬ v 94 := u5x0 (d2102 v h) (neg2 b4) (neg2 b14) (neg2 b53) (neg2 b51)
  have b96 : ¬ v 96 := u5x0 (d2314 v h) (neg2 b13) (neg2 b79) (neg2 b77) (neg2 b1)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b121 : ¬ v 121 := u2x0 h.g5.c741 b62
  have b21 : ¬ v 21 := u4x2 h.g0.c41 (neg2 b5) (neg2 b9) (neg2 b23)
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  exact u6x6 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138 b104

theorem d2316 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 92 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  exact u4x4 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b33) (neg2 b34)

theorem d2317 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 32 ∨ ¬ v 59 ∨ ¬ v 51 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g1.c158 (neg2 b4) (neg2 b10) (neg2 b32) (neg2 b35)

theorem d2318 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b92 : v 92 := u4x0 (d2313 v h) b86 b88 (neg2 b1)
  have b75 : ¬ v 75 := u4x0 (d2301 v h) b86 b88 (neg2 b1)
  have b4 : v 4 := u4x0 (d2290 v h) b86 b88 (neg2 b1)
  have b5 : v 5 := u4x0 (d2269 v h) b86 b88 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b49 : ¬ v 49 := u3x1 h.g3.c459 (neg2 b85) b2
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b79 : ¬ v 79 := u7x0 (d2315 v h) (neg2 b76) (neg2 b85) (neg2 b92) (neg2 b4) (neg2 b5) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b58 : ¬ v 58 := u5x0 (d1909 v h) (neg2 b92) (neg2 b89) (neg2 b7) (neg2 b5)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b15 : ¬ v 15 := u4x2 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b16)
  have b60 : ¬ v 60 := u5x0 (d2316 v h) (neg2 b89) (neg2 b7) (neg2 b92) (neg2 b5)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b94 : ¬ v 94 := u5x0 (d2317 v h) (neg2 b32) (neg2 b59) (neg2 b51) (neg2 b4)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  exact u4x4 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d2319 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 87 ∨ ¬ v 92 ∨ v 75 ∨ ¬ v 4 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b51 : ¬ v 51 := u3x1 h.g2.c434 (neg2 b74) b3
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b16 : ¬ v 16 := u4x3 h.g0.c112 (neg2 b4) (neg2 b8) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g3.c519 (neg2 b92) b16
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  exact u11x11 (d2263 v h) (neg2 b90) b103 b120 b137 (neg2 b49) b75 (neg2 b87) (neg2 b4) (neg2 b92) b86 (neg2 b1)

theorem d2320 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 89 ∨ ¬ v 74 ∨ ¬ v 87 ∨ ¬ v 92 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b15 : ¬ v 15 := u10x0 (d2265 v h) (neg2 b3) (neg2 b89) b134 b117 b100 (neg2 b74) (neg2 b87) (neg2 b4) (neg2 b92)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  exact u7x7 (d1103 v h) b6 b104 b138 b121 (neg2 b51) (neg2 b78) b137

theorem d2321 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b5 : v 5 := u4x0 (d2269 v h) b86 b88 (neg2 b1)
  have b4 : v 4 := u4x0 (d2290 v h) b86 b88 (neg2 b1)
  have b75 : ¬ v 75 := u4x0 (d2301 v h) b86 b88 (neg2 b1)
  have b92 : v 92 := u4x0 (d2313 v h) b86 b88 (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2318 v h) b86 b88 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b90 : ¬ v 90 := u8x0 (d2319 v h) (neg2 b87) (neg2 b92) b75 (neg2 b4) (neg2 b5) b86 (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b51 : ¬ v 51 := u8x0 (d2320 v h) (neg2 b89) (neg2 b74) (neg2 b87) (neg2 b92) (neg2 b4) (neg2 b5) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b64 : ¬ v 64 := u4x0 (d2268 v h) (neg2 b52) (neg2 b89) (neg2 b92)
  have b58 : ¬ v 58 := u5x0 (d2181 v h) (neg2 b89) (neg2 b6) (neg2 b8) (neg2 b92)
  have b15 : ¬ v 15 := u4x2 h.g0.c115 (neg2 b6) (neg2 b8) (neg2 b16)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b81 : ¬ v 81 := u7x0 (d2131 v h) (neg2 b89) (neg2 b54) b15 (neg2 b6) (neg2 b87) (neg2 b4)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : ¬ v 94 := u5x0 (d1656 v h) (neg2 b1) (neg2 b43) (neg2 b63) (neg2 b49)
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2323 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 14 ∨ ¬ v 90 ∨ v 5 ∨ ¬ v 74 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b53 : ¬ v 53 := u5x0 (d2183 v h) (neg2 b94) (neg2 b74) (neg2 b49) (neg2 b1)
  have b55 : ¬ v 55 := u5x1 (d1559 v h) (neg2 b94) (neg2 b74) (neg2 b1) (neg2 b49)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : ¬ v 80 := u8x3 (d2033 v h) (neg2 b90) (neg2 b54) (neg2 b20) b103 b120 b137 (neg2 b14)
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2324 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 94 ∨ ¬ v 90 ∨ v 4 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b77 : ¬ v 77 := u4x2 (d1293 v h) b2 b4 (neg2 b86)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u4x1 (d1806 v h) b2 (neg2 b86) b4
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b91 : ¬ v 91 := u5x0 (d2144 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b96 : ¬ v 96 := u5x0 (d2292 v h) (neg2 b20) (neg2 b80) (neg2 b14) (neg2 b79)
  have b138 : ¬ v 138 := u5x0 (d1766 v h) (neg2 b80) (neg2 b86) (neg2 b53) (neg2 b90)
  have b63 : ¬ v 63 := u4x2 (d1874 v h) b76 (neg2 b86) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g1.c201 (neg2 b14) (neg2 b20) (neg2 b21)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b6 : v 6 := u7x4 (d1663 v h) (neg2 b53) (neg2 b90) (neg2 b1) b15 b138 (neg2 b74)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  exact u12x12 (d1745 v h) (neg2 b64) (neg2 b86) (neg2 b53) (neg2 b95) (neg2 b10) b139 b105 b15 (neg2 b21) (neg2 b80) b122 (neg2 b6)

theorem d2325 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 54 ∨ ¬ v 90 ∨ v 103 ∨ v 120 ∨ v 137 ∨ v 4 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  exact u8x8 (d2033 v h) (neg2 b90) (neg2 b54) (neg2 b20) (neg2 b80) b103 b120 b137 (neg2 b14)

theorem d2326 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 5 ∨ v 4 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b74 : v 74 := u4x1 (d1806 v h) b2 (neg2 b86) b4
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b94 : ¬ v 94 := u8x0 (d2323 v h) (neg2 b14) (neg2 b90) b5 (neg2 b74) b92 (neg2 b86) (neg2 b1)
  have b53 : ¬ v 53 := u7x0 (d2324 v h) b94 (neg2 b90) b4 b92 (neg2 b86) (neg2 b1)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b80 : ¬ v 80 := u8x0 (d2325 v h) (neg2 b54) (neg2 b90) b103 b120 b137 b4 (neg2 b86)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b96 : v 96 := u7x1 (d1991 v h) (neg2 b91) (neg2 b86) (neg2 b54) (neg2 b74) (neg2 b14) (neg2 b1)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b15 : ¬ v 15 := u6x1 (d1990 v h) (neg2 b81) (neg2 b86) (neg2 b90) (neg2 b14) b4
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2327 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 31 ∨ ¬ v 59 ∨ ¬ v 49 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g0.c64 (neg2 b1) (neg2 b9) (neg2 b31) (neg2 b35)

theorem d2328 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 26 ∨ ¬ v 14 ∨ ¬ v 89 ∨ ¬ v 74 ∨ v 4 ∨ v 92 ∨ ¬ v 49 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b85 : ¬ v 85 := u3x0 h.g3.c459 (neg2 b49) b2
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b20 : ¬ v 20 := u6x3 (d2239 v h) (neg2 b15) (neg2 b14) (neg2 b89) (neg2 b26) (neg2 b74)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b80 : ¬ v 80 := u4x1 (d1986 v h) b20 b85 b4
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u5x5 (d2133 v h) (neg2 b57) (neg2 b7) (neg2 b91) (neg2 b74) (neg2 b1)

theorem d2329 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 15 ∨ v 94 ∨ ¬ v 89 ∨ v 4 ∨ v 92 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  have b58 : ¬ v 58 := u5x0 (d1870 v h) (neg2 b21) (neg2 b89) (neg2 b86) (neg2 b20)
  have b81 : ¬ v 81 := u5x3 (d1648 v h) b27 b15 (neg2 b89) (neg2 b54)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2330 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 4 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b74 : v 74 := u4x1 (d1806 v h) b2 (neg2 b86) b4
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b94 : ¬ v 94 := u5x0 (d2327 v h) (neg2 b31) (neg2 b59) (neg2 b49) (neg2 b1)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b15 : ¬ v 15 := u9x0 (d2328 v h) (neg2 b26) (neg2 b14) (neg2 b89) (neg2 b74) b4 b92 (neg2 b49) (neg2 b1)
  have b91 : v 91 := u7x0 (d2329 v h) b15 b94 (neg2 b89) b4 b92 (neg2 b86)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g0.c63 (neg2 b1) (neg2 b7) (neg2 b31) (neg2 b34)

theorem d2331 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 14 ∨ ¬ v 5 ∨ ¬ v 90 ∨ ¬ v 74 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b53 : ¬ v 53 := u5x0 (d2183 v h) (neg2 b94) (neg2 b74) (neg2 b49) (neg2 b1)
  have b55 : ¬ v 55 := u5x1 (d1559 v h) (neg2 b94) (neg2 b74) (neg2 b1) (neg2 b49)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b80 : ¬ v 80 := u8x3 (d2033 v h) (neg2 b90) (neg2 b54) (neg2 b20) b103 b120 b137 (neg2 b14)
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2332 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ ¬ v 54 ∨ v 94 ∨ ¬ v 14 ∨ v 4 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b77 : ¬ v 77 := u4x2 (d1293 v h) b2 b4 (neg2 b86)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u4x1 (d1806 v h) b2 (neg2 b86) b4
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b91 : ¬ v 91 := u7x0 (d1991 v h) b96 (neg2 b86) (neg2 b54) (neg2 b74) (neg2 b14) (neg2 b1)
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b64 : ¬ v 64 := u5x0 (d1459 v h) (neg2 b17) (neg2 b95) (neg2 b14) (neg2 b86)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : ¬ v 20 := u4x3 (d1874 v h) b76 (neg2 b86) (neg2 b63)
  exact u4x4 (d1483 v h) b20 (neg2 b80) (neg2 b86) b4

theorem d2333 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 92 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u3x0 (d2321 v h) b88 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b74 : v 74 := u4x1 (d1806 v h) b2 (neg2 b86) b4
  have b89 : ¬ v 89 := u5x0 (d2330 v h) b4 b92 (neg2 b86) (neg2 b1)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u6x1 (d2326 v h) (neg2 b90) b4 b92 (neg2 b86) (neg2 b1)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b33 : ¬ v 33 := u5x0 (d1558 v h) (neg2 b86) (neg2 b74) (neg2 b5) (neg2 b1)
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b94 : ¬ v 94 := u8x0 (d2331 v h) (neg2 b14) (neg2 b5) (neg2 b90) (neg2 b74) b92 (neg2 b86) (neg2 b1)
  have b53 : ¬ v 53 := u7x0 (d2324 v h) b94 (neg2 b90) b4 b92 (neg2 b86) (neg2 b1)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b96 : v 96 := u8x0 (d2332 v h) (neg2 b54) b94 (neg2 b14) b4 b92 (neg2 b86) (neg2 b1)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b15 : ¬ v 15 := u6x1 (d1990 v h) (neg2 b81) (neg2 b86) (neg2 b90) (neg2 b14) b4
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b55 : ¬ v 55 := u9x0 (d1555 v h) (neg2 b74) (neg2 b1) b105 b122 b139 b15 (neg2 b54) (neg2 b5)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : ¬ v 80 := u5x2 (d2292 v h) (neg2 b96) (neg2 b20) (neg2 b14) (neg2 b79)
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2334 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 90 ∨ v 5 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b53 : ¬ v 53 := u5x0 (d2183 v h) (neg2 b94) (neg2 b74) (neg2 b49) (neg2 b1)
  have b14 : ¬ v 14 := u8x1 (d2323 v h) (neg2 b94) (neg2 b90) b5 (neg2 b74) b92 (neg2 b86) (neg2 b1)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  exact u3x3 h.g3.c468 (neg2 b86) (neg2 b54) b14

theorem d2335 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 94 ∨ v 76 ∨ ¬ v 90 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b91 : ¬ v 91 := u5x0 (d2144 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b138 : ¬ v 138 := u5x0 (d1766 v h) (neg2 b80) (neg2 b86) (neg2 b53) (neg2 b90)
  have b96 : ¬ v 96 := u7x0 (d1771 v h) b75 b138 (neg2 b4) (neg2 b80) (neg2 b86) (neg2 b90)
  have b64 : ¬ v 64 := u7x0 (d1772 v h) b138 (neg2 b4) b94 (neg2 b80) (neg2 b86) (neg2 b90)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b60 : ¬ v 60 := u4x3 (d1364 v h) (neg2 b95) (neg2 b4) (neg2 b86)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b20 : ¬ v 20 := u4x3 (d1874 v h) b76 (neg2 b86) (neg2 b63)
  have b101 : ¬ v 101 := u2x0 h.g4.c591 b60
  have b62 : ¬ v 62 := u5x0 (d1773 v h) (neg2 b10) (neg2 b95) (neg2 b86) (neg2 b4)
  have b118 : v 118 := u8x4 (d1774 v h) b20 b100 b134 b117 b101 b135 (neg2 b80)
  exact u2x2 h.g5.c716 (neg2 b118) b62

theorem d2336 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 5 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b94 : ¬ v 94 := u6x0 (d2334 v h) (neg2 b90) b5 b92 (neg2 b86) (neg2 b1)
  have b53 : ¬ v 53 := u8x0 (d2335 v h) b94 b76 (neg2 b90) (neg2 b4) b92 (neg2 b86) (neg2 b1)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b91 : ¬ v 91 := u12x0 (d2134 v h) (neg2 b54) (neg2 b74) (neg2 b90) (neg2 b86) (neg2 b4) (neg2 b52) (neg2 b14) b103 b120 (neg2 b49) (neg2 b1)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b138 : v 138 := u7x2 (d1771 v h) (neg2 b96) b75 (neg2 b4) (neg2 b80) (neg2 b86) (neg2 b90)
  have b23 : v 23 := u3x2 h.g4.c553 (neg2 b96) (neg2 b80)
  have b15 : v 15 := u3x2 h.g6.c869 (neg2 b138) (neg2 b54)
  exact u4x4 h.g1.c206 (neg2 b15) (neg2 b17) (neg2 b21) (neg2 b23)

theorem d2337 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 92 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : v 4 := u4x0 (d2333 v h) b92 b88 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b86 : v 86 := u3x0 (d2321 v h) b88 (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b90 : ¬ v 90 := u6x0 (d2336 v h) b5 (neg2 b4) b92 (neg2 b86) (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b64 : ¬ v 64 := u5x0 (d1649 v h) (neg2 b6) (neg2 b89) (neg2 b86) (neg2 b4)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b77 : ¬ v 77 := u5x3 (d1217 v h) b5 b15 (neg2 b49) (neg2 b54)
  have b81 : ¬ v 81 := u6x2 (d1659 v h) (neg2 b89) (neg2 b4) (neg2 b86) b135 (neg2 b52)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u5x5 (d2327 v h) (neg2 b94) (neg2 b31) (neg2 b59) (neg2 b49) (neg2 b1)

theorem d2338 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 94 ∨ ¬ v 79 ∨ v 50 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  exact u5x5 (d2145 v h) (neg2 b94) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)

theorem d2339 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 90 ∨ ¬ v 5 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b53 : ¬ v 53 := u5x0 (d2338 v h) (neg2 b94) (neg2 b79) b50 (neg2 b1)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b74 : ¬ v 74 := u8x4 (d2331 v h) (neg2 b94) (neg2 b14) (neg2 b5) (neg2 b90) b92 (neg2 b86) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b93 : ¬ v 93 := u5x0 (d2302 v h) (neg2 b13) (neg2 b79) (neg2 b77) (neg2 b1)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  exact u5x5 (d2056 v h) (neg2 b91) (neg2 b35) (neg2 b59) (neg2 b9) (neg2 b49)

theorem d2340 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 94 ∨ ¬ v 90 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b76 : v 76 := u8x2 (d2335 v h) (neg2 b53) b94 (neg2 b90) (neg2 b4) b92 (neg2 b86) (neg2 b1)
  have b91 : ¬ v 91 := u5x0 (d2144 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  exact u5x5 (d2302 v h) (neg2 b93) (neg2 b13) (neg2 b79) (neg2 b77) (neg2 b1)

theorem d2341 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 5 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b94 : ¬ v 94 := u6x0 (d2339 v h) (neg2 b90) (neg2 b5) b92 (neg2 b86) (neg2 b1)
  have b53 : ¬ v 53 := u7x0 (d2340 v h) b94 (neg2 b90) (neg2 b4) b92 (neg2 b86) (neg2 b1)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b76 : ¬ v 76 := u3x0 h.g3.c453 (neg2 b81) b25
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b33 : ¬ v 33 := u5x0 (d1558 v h) (neg2 b86) (neg2 b74) (neg2 b5) (neg2 b1)
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b6 : ¬ v 6 := u4x1 h.g1.c141 (neg2 b4) (neg2 b26) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g1.c216 (neg2 b14) (neg2 b26) (neg2 b27)
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b80 : ¬ v 80 := u7x4 (d1771 v h) (neg2 b96) b75 b138 (neg2 b4) (neg2 b86) (neg2 b90)
  have b55 : ¬ v 55 := u9x0 (d1555 v h) (neg2 b74) (neg2 b1) b105 b122 b139 b15 (neg2 b54) (neg2 b5)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d2342 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b86 : v 86 := u3x0 (d2321 v h) b88 (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b4 : v 4 := u4x0 (d2333 v h) b92 b88 (neg2 b1)
  have b5 : v 5 := u4x0 (d2337 v h) b92 b88 (neg2 b1)
  have b90 : ¬ v 90 := u6x0 (d2341 v h) (neg2 b5) (neg2 b4) b92 (neg2 b86) (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b64 : ¬ v 64 := u5x0 (d1649 v h) (neg2 b6) (neg2 b89) (neg2 b86) (neg2 b4)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b81 : ¬ v 81 := u6x2 (d1659 v h) (neg2 b89) (neg2 b4) (neg2 b86) b135 (neg2 b52)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b91 : ¬ v 91 := u4x2 (d1825 v h) (neg2 b59) (neg2 b94) (neg2 b63)
  have b74 : ¬ v 74 := u6x4 (d1563 v h) (neg2 b35) (neg2 b89) (neg2 b5) (neg2 b9) (neg2 b1)
  have b76 : ¬ v 76 := u9x1 (d2164 v h) b91 b138 b121 b104 (neg2 b89) (neg2 b5) b92 (neg2 b1)
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d2343 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 79 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u3x0 (d2321 v h) b88 (neg2 b1)
  have b92 : v 92 := u3x0 (d2342 v h) b88 (neg2 b1)
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b63 : ¬ v 63 := u4x2 (d1874 v h) b76 (neg2 b86) (neg2 b20)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b60 : ¬ v 60 := u5x0 (d1444 v h) (neg2 b86) (neg2 b46) (neg2 b92) (neg2 b44)
  have b4 : ¬ v 4 := u5x3 (d1269 v h) (neg2 b92) (neg2 b44) (neg2 b64) (neg2 b52)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g1.c262 (neg2 b14) (neg2 b44) (neg2 b46)
  have b94 : ¬ v 94 := u5x0 (d2327 v h) (neg2 b31) (neg2 b59) (neg2 b49) (neg2 b1)
  have b54 : ¬ v 54 := u3x1 h.g3.c519 (neg2 b92) b16
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b13 : ¬ v 13 := u4x0 h.g1.c211 (neg2 b14) (neg2 b25) (neg2 b26)
  exact u4x4 (d1697 v h) b13 (neg2 b79) (neg2 b53) b75

theorem d2344 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u3x0 (d2321 v h) b88 (neg2 b1)
  have b92 : v 92 := u3x0 (d2342 v h) b88 (neg2 b1)
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b76 : v 76 := u4x0 (d2343 v h) (neg2 b79) b88 (neg2 b1)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b4 : v 4 := u4x1 (d1293 v h) b2 (neg2 b77) (neg2 b86)
  have b96 : ¬ v 96 := u5x0 (d2314 v h) (neg2 b13) (neg2 b79) (neg2 b77) (neg2 b1)
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b53 : ¬ v 53 := u5x0 (d2338 v h) (neg2 b94) (neg2 b79) b50 (neg2 b1)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  exact u4x4 h.g0.c112 (neg2 b4) (neg2 b8) (neg2 b14) (neg2 b16)

theorem d2345 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b86 : v 86 := u3x0 (d2321 v h) b88 (neg2 b1)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b92 : v 92 := u3x0 (d2342 v h) b88 (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b79 : ¬ v 79 := u3x0 (d2344 v h) b88 (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b64 : ¬ v 64 := u4x0 (d2268 v h) (neg2 b52) (neg2 b89) (neg2 b92)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b4 : ¬ v 4 := u4x0 h.g0.c126 (neg2 b6) (neg2 b20) (neg2 b21)
  have b74 : ¬ v 74 := u4x0 (d1885 v h) (neg2 b86) (neg2 b20) (neg2 b63)
  exact u4x4 (d1806 v h) b2 b74 (neg2 b86) b4

theorem d2346 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 92 ∨ ¬ v 90 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b5 : ¬ v 5 := u6x3 (d2280 v h) (neg2 b90) b92 b4 b86 (neg2 b1)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  exact u9x9 (d2225 v h) b4 (neg2 b90) b138 b104 b121 (neg2 b75) b92 b86 (neg2 b1)

theorem d2347 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 92 ∨ ¬ v 90 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u5x0 (d2346 v h) b92 (neg2 b90) b86 (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b85 : ¬ v 85 := u9x0 (d2234 v h) (neg2 b90) b138 b104 b121 (neg2 b75) b92 b86 (neg2 b1)
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b6 : ¬ v 6 := u4x1 h.g0.c111 (neg2 b4) (neg2 b14) (neg2 b15)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  exact u3x3 h.g3.c501 (neg2 b90) (neg2 b78) b6

theorem d2348 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 90 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b4 : v 4 := u5x0 (d2346 v h) b92 (neg2 b90) b86 (neg2 b1)
  have b5 : v 5 := u5x0 (d2347 v h) b92 (neg2 b90) b86 (neg2 b1)
  have b75 : ¬ v 75 := u7x2 (d2296 v h) (neg2 b90) b92 (neg2 b4) (neg2 b5) b86 (neg2 b1)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b87 : ¬ v 87 := u7x1 (d2310 v h) (neg2 b90) b92 b75 (neg2 b4) (neg2 b5) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g0.c106 (neg2 b4) (neg2 b13) (neg2 b14)
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b76 : ¬ v 76 := u8x1 (d2303 v h) (neg2 b79) (neg2 b85) b92 (neg2 b4) (neg2 b5) b86 (neg2 b1)
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d2349 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 4 ∨ ¬ v 90 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : v 92 := u4x0 (d2348 v h) (neg2 b90) b86 (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b64 : ¬ v 64 := u4x0 (d2112 v h) (neg2 b92) (neg2 b75) (neg2 b1)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b94 : ¬ v 94 := u4x0 (d2202 v h) (neg2 b63) (neg2 b15) (neg2 b88)
  have b85 : ¬ v 85 := u10x0 (d2251 v h) (neg2 b15) (neg2 b53) (neg2 b90) b95 (neg2 b63) b101 b135 b118 b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  exact u4x4 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26) (neg2 b27)

theorem d2350 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 15 ∨ ¬ v 5 ∨ ¬ v 92 ∨ ¬ v 79 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b64 : ¬ v 64 := u4x0 (d2112 v h) (neg2 b92) (neg2 b75) (neg2 b1)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  exact u6x6 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138 b104

theorem d2351 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 74 ∨ v 4 ∨ ¬ v 79 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2279 v h) b75 b4 b2
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b77 : ¬ v 77 := u5x3 (d1556 v h) (neg2 b87) (neg2 b1) (neg2 b13) (neg2 b79)
  exact u2x2 h.g3.c449 (neg2 b76) b77

theorem d2352 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 4 ∨ ¬ v 90 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u5x0 (d2349 v h) b4 (neg2 b90) b86 (neg2 b1)
  have b92 : v 92 := u4x0 (d2348 v h) (neg2 b90) b86 (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b64 : ¬ v 64 := u4x0 (d2112 v h) (neg2 b92) (neg2 b75) (neg2 b1)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b15 : v 15 := u6x1 (d2350 v h) (neg2 b75) (neg2 b5) (neg2 b92) (neg2 b79) (neg2 b1)
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b94 : ¬ v 94 := u4x0 (d2202 v h) (neg2 b63) (neg2 b15) (neg2 b88)
  have b85 : ¬ v 85 := u10x0 (d2251 v h) (neg2 b15) (neg2 b53) (neg2 b90) b95 (neg2 b63) b101 b135 b118 b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  exact u4x4 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26) (neg2 b27)

theorem d2353 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 90 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b92 : v 92 := u4x0 (d2348 v h) (neg2 b90) b86 (neg2 b1)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b5 : v 5 := u5x0 (d2349 v h) b4 (neg2 b90) b86 (neg2 b1)
  have b75 : ¬ v 75 := u5x0 (d2352 v h) b4 (neg2 b90) b86 (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2279 v h) b75 b4 b2
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b74 : v 74 := u6x1 (d2351 v h) b75 b4 (neg2 b79) b86 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b103 : ¬ v 103 := u3x0 (d989 v h) (neg2 b88) (neg2 b74)
  have b94 : ¬ v 94 := u5x1 (d2183 v h) (neg2 b53) (neg2 b74) (neg2 b49) (neg2 b1)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  exact u14x14 (d2259 v h) (neg2 b90) b94 (neg2 b78) (neg2 b74) b134 b117 b100 b85 b103 b120 b137 b75 b4 (neg2 b92)

theorem d2354 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 4 ∨ ¬ v 92 ∨ ¬ v 14 ∨ ¬ v 90 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b6 : ¬ v 6 := u4x1 h.g0.c111 (neg2 b4) (neg2 b14) (neg2 b15)
  have b51 : ¬ v 51 := u3x1 h.g3.c485 (neg2 b88) b6
  have b3 : ¬ v 3 := u6x4 (d1998 v h) (neg2 b88) (neg2 b92) b6 b5 (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  exact u3x3 h.g2.c442 (neg2 b75) (neg2 b52) b3

theorem d2355 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 90 ∨ v 86 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b51 : ¬ v 51 := u3x1 h.g3.c485 (neg2 b88) b6
  have b78 : ¬ v 78 := u3x1 h.g3.c501 (neg2 b90) b6
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d2356 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b92 : v 92 := u4x0 (d2348 v h) (neg2 b90) b86 (neg2 b1)
  have b4 : v 4 := u4x0 (d2353 v h) (neg2 b90) b86 (neg2 b1)
  have b5 : v 5 := u6x0 (d2354 v h) (neg2 b4) (neg2 b92) (neg2 b14) (neg2 b90) (neg2 b1)
  have b6 : v 6 := u4x0 (d2355 v h) (neg2 b90) b86 (neg2 b88)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b75 : ¬ v 75 := u6x0 (d2350 v h) b15 (neg2 b5) (neg2 b92) (neg2 b79) (neg2 b1)
  have b87 : ¬ v 87 := u8x1 (d2319 v h) (neg2 b90) (neg2 b92) b75 (neg2 b4) (neg2 b5) b86 (neg2 b1)
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b76 : ¬ v 76 := u7x1 (d2315 v h) (neg2 b79) (neg2 b85) (neg2 b92) (neg2 b4) (neg2 b5) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  exact u3x3 h.g2.c434 (neg2 b74) (neg2 b51) b3

theorem d2357 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 15 ∨ ¬ v 14 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 4 ∨ v 86 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  exact u4x4 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26) (neg2 b27)

theorem d2359 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 78 ∨ ¬ v 15 ∨ ¬ v 14 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b63 : ¬ v 63 := u4x0 (d1278 v h) (neg2 b91) (neg2 b15) (neg2 b88)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b134 : ¬ v 134 := u2x0 h.g6.c833 b63
  have b20 : ¬ v 20 := u4x2 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b21)
  exact u8x8 (d2219 v h) b20 b134 (neg2 b55) (neg2 b78) b4 b101 b135 b118

theorem d2361 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 94 ∨ ¬ v 58 ∨ ¬ v 15 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 50 ∨ v 4 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b91 : ¬ v 91 := u5x0 (d2015 v h) (neg2 b51) (neg2 b15) (neg2 b53) (neg2 b6)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b26 : ¬ v 26 := u5x1 (d1594 v h) (neg2 b75) (neg2 b58) (neg2 b20) (neg2 b56)
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b81 : ¬ v 81 := u5x0 (d2003 v h) (neg2 b58) b26 (neg2 b51) b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2362 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 50 ∨ v 4 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b57 : ¬ v 57 := u9x0 (d2357 v h) (neg2 b15) (neg2 b14) b101 b135 b118 b4 b86 (neg2 b88)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b85 : ¬ v 85 := u10x0 (d2361 v h) b94 (neg2 b58) (neg2 b15) (neg2 b75) (neg2 b14) (neg2 b50) b4 b92 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b51 : ¬ v 51 := u6x3 (d2110 v h) b4 (neg2 b78) b118 b101 b135
  have b91 : ¬ v 91 := u9x0 (d2359 v h) (neg2 b78) (neg2 b15) (neg2 b14) b101 b135 b118 b4 (neg2 b88)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b8 : v 8 := u4x0 (d1624 v h) (neg2 b78) (neg2 b52) b91
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b28 : ¬ v 28 := u5x1 (d1630 v h) (neg2 b75) (neg2 b8) (neg2 b52) (neg2 b58)
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  have b81 : ¬ v 81 := u4x3 (d1284 v h) b28 b91 (neg2 b58)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2363 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 57 ∨ v 15 ∨ ¬ v 14 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 4 ∨ v 92 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b91 : ¬ v 91 := u5x0 (d2273 v h) (neg2 b57) (neg2 b53) (neg2 b14) (neg2 b85)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  exact u4x4 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d2364 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 14 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  exact u4x4 h.g1.c217 (neg2 b14) (neg2 b16) (neg2 b26) (neg2 b28)

theorem d2365 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 53 ∨ ¬ v 57 ∨ v 15 ∨ ¬ v 14 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 4 ∨ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u12x0 (d2363 v h) (neg2 b26) (neg2 b27) (neg2 b57) b15 (neg2 b14) b138 b104 b121 b4 b92 (neg2 b53)
  have b91 : ¬ v 91 := u5x0 (d2364 v h) (neg2 b26) (neg2 b57) (neg2 b14) (neg2 b53)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  exact u4x4 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d2366 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 15 ∨ ¬ v 14 ∨ v 101 ∨ v 135 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 118 ∨ v 4 ∨ v 92 ∨ v 86 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  exact u11x11 (d2365 v h) (neg2 b26) (neg2 b27) (neg2 b53) (neg2 b57) b15 (neg2 b14) b138 b104 b121 b4 b92

theorem d2367 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 85 ∨ ¬ v 58 ∨ v 15 ∨ ¬ v 75 ∨ v 5 ∨ v 4 ∨ v 90 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b96 : v 96 := u6x1 (d2106 v h) (neg2 b91) (neg2 b88) (neg2 b51) (neg2 b75) (neg2 b1)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b26 : v 26 := u5x2 (d2003 v h) (neg2 b81) (neg2 b58) (neg2 b51) b4
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  have b139 : ¬ v 139 := u3x0 h.g6.c879 (neg2 b81) b27
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  have b105 : ¬ v 105 := u3x0 h.g5.c629 (neg2 b81) b27
  exact u7x7 (d1427 v h) b139 b105 b122 b5 b103 b90 b15

theorem d2368 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  exact u4x4 h.g2.c321 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d2369 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 81 ∨ v 103 ∨ v 15 ∨ v 5 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b139 : ¬ v 139 := u3x0 h.g6.c879 (neg2 b81) b27
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  have b105 : ¬ v 105 := u3x0 h.g5.c629 (neg2 b81) b27
  exact u7x7 (d1427 v h) b139 b105 b122 b5 b103 b90 b15

theorem d2370 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 94 ∨ ¬ v 58 ∨ v 15 ∨ ¬ v 75 ∨ v 5 ∨ v 4 ∨ v 92 ∨ v 90 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b91 : ¬ v 91 := u9x0 (d2367 v h) (neg2 b85) (neg2 b58) b15 (neg2 b75) b5 b4 b90 (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  have b63 : ¬ v 63 := u5x0 (d2368 v h) (neg2 b21) (neg2 b20) (neg2 b85) (neg2 b88)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b95 : ¬ v 95 := u4x1 (d2004 v h) (neg2 b64) (neg2 b75) (neg2 b1)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u6x0 (d2369 v h) (neg2 b81) b103 b15 b5 b90
  have b26 : v 26 := u5x2 (d2003 v h) (neg2 b81) (neg2 b58) (neg2 b51) b4
  exact u4x4 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d2371 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 14 ∨ v 5 ∨ v 4 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b90 : ¬ v 90 := u3x0 (d2356 v h) b86 (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : ¬ v 15 := u8x0 (d2362 v h) (neg2 b75) (neg2 b14) (neg2 b50) b4 b92 b86 (neg2 b1)
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b57 : ¬ v 57 := u13x0 (d2366 v h) b15 (neg2 b14) b101 b135 b138 b104 b121 b118 b4 b92 b86 (neg2 b88)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b85 : ¬ v 85 := u10x0 (d2370 v h) b94 (neg2 b58) b15 (neg2 b75) b5 b4 b92 b90 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b6 : v 6 := u7x6 (d1941 v h) (neg2 b78) b15 b104 b121 b89 b138
  have b51 : ¬ v 51 := u6x3 (d2110 v h) b4 (neg2 b78) b118 b101 b135
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b27 : ¬ v 27 := u4x3 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b25)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b81 : ¬ v 81 := u6x1 (d2369 v h) b27 b103 b15 b5 b90
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2372 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 74 ∨ v 4 ∨ v 86 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u4x0 (d2279 v h) b75 b4 b2
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  exact u3x3 h.g3.c475 (neg2 b87) (neg2 b77) b2

theorem d2373 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 4 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b75 : v 75 := u5x0 (d2372 v h) b74 b4 b86 b2
  have b14 : ¬ v 14 := u7x1 (d2371 v h) (neg2 b75) b5 b4 b92 b86 (neg2 b1)
  have b85 : ¬ v 85 := u3x0 h.g3.c460 (neg2 b53) b14
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : ¬ v 78 := u7x1 (d2254 v h) (neg2 b50) b134 b117 b100 b4 b2
  exact u2x2 h.g3.c474 (neg2 b87) b78

theorem d2374 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 85 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 15 ∨ ¬ v 14 ∨ v 4 ∨ v 92 ∨ v 86 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b91 : ¬ v 91 := u4x0 (d2089 v h) (neg2 b94) (neg2 b53) (neg2 b51)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b23 : ¬ v 23 := u4x3 h.g1.c203 (neg2 b14) (neg2 b17) (neg2 b20)
  have b21 : ¬ v 21 := u4x1 h.g1.c276 (neg2 b20) (neg2 b26) (neg2 b27)
  have b55 : ¬ v 55 := u3x1 h.g4.c537 (neg2 b94) b23
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  exact u13x13 (d2366 v h) (neg2 b57) b15 (neg2 b14) b101 b135 b138 b104 b121 b118 b4 b92 b86 (neg2 b88)

theorem d2375 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 27 ∨ v 121 ∨ v 104 ∨ v 138 ∨ v 15 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b139 : ¬ v 139 := u3x0 h.g6.c879 (neg2 b81) b27
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  have b105 : ¬ v 105 := u3x0 h.g5.c629 (neg2 b81) b27
  exact u8x8 (d1277 v h) b15 (neg2 b53) b122 b105 b121 b104 b139 b138

theorem d2376 (v : Nat → Prop) (h : Inputs v) : v 121 ∨ v 104 ∨ v 138 ∨ ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 14 ∨ v 4 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : ¬ v 121 := fun z => rejected (Or.inl z)
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b15 : ¬ v 15 := u8x0 (d2362 v h) (neg2 b75) (neg2 b14) (neg2 b50) b4 b92 b86 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b94 : ¬ v 94 := u11x0 (d2374 v h) (neg2 b85) b101 b135 b118 b15 (neg2 b14) b4 b92 b86 (neg2 b88)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b5 : v 5 := u5x0 (d2373 v h) b4 b92 b86 (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b57 : ¬ v 57 := u13x0 (d2366 v h) b15 (neg2 b14) b101 b135 b138 b104 b121 b118 b4 b92 b86 (neg2 b88)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25)
  have b81 : ¬ v 81 := u7x0 (d2375 v h) b27 b121 b104 b138 b15 (neg2 b53)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b91 : ¬ v 91 := u6x0 (d2106 v h) b96 (neg2 b88) (neg2 b51) (neg2 b75) (neg2 b1)
  have b64 : ¬ v 64 := u4x0 (d2004 v h) (neg2 b95) (neg2 b75) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  exact u4x4 h.g2.c321 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d2377 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 121 ∨ ¬ v 85 ∨ ¬ v 75 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b96 : v 96 := u6x1 (d2106 v h) (neg2 b91) (neg2 b88) (neg2 b51) (neg2 b75) (neg2 b1)
  have b57 : ¬ v 57 := u5x1 (d2021 v h) (neg2 b91) (neg2 b51) (neg2 b88) (neg2 b6)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b26 : v 26 := u5x2 (d2003 v h) (neg2 b81) (neg2 b58) (neg2 b51) b4
  have b27 : v 27 := u3x2 h.g5.c746 (neg2 b121) (neg2 b58)
  exact u4x4 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d2378 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 121 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : ¬ v 56 := u3x1 h.g5.c745 (neg2 b121) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d2379 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 4 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b91 : ¬ v 91 := u6x0 (d2377 v h) (neg2 b121) (neg2 b85) (neg2 b75) b4 (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b21 : v 21 := u3x0 (d2378 v h) (neg2 b121) (neg2 b88)
  have b63 : ¬ v 63 := u5x0 (d2368 v h) (neg2 b21) (neg2 b20) (neg2 b85) (neg2 b88)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b45 : v 45 := u3x2 h.g6.c748 (neg2 b121) (neg2 b64)
  exact u4x4 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43) (neg2 b45)

theorem d2380 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 104 ∨ ¬ v 75 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b27 : v 27 := u3x2 h.g5.c621 (neg2 b104) (neg2 b58)
  exact u4x4 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d2381 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 14 ∨ v 4 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b5 : v 5 := u5x0 (d2373 v h) b4 b92 b86 (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b58 : ¬ v 58 := u5x0 (d2380 v h) (neg2 b104) (neg2 b75) (neg2 b5) (neg2 b1)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  have b91 : ¬ v 91 := u5x0 (d2273 v h) (neg2 b57) (neg2 b53) (neg2 b14) (neg2 b85)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b21 : ¬ v 21 := u4x1 h.g1.c276 (neg2 b20) (neg2 b26) (neg2 b27)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : ¬ v 56 := u3x1 h.g5.c620 (neg2 b104) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d2382 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 138 ∨ ¬ v 75 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b27 : v 27 := u3x2 h.g6.c871 (neg2 b138) (neg2 b58)
  exact u4x4 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d2383 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 14 ∨ v 4 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b5 : v 5 := u5x0 (d2373 v h) b4 b92 b86 (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b121 : ¬ v 121 := u7x0 (d2379 v h) (neg2 b85) (neg2 b75) (neg2 b5) b4 b92 (neg2 b1)
  have b104 : ¬ v 104 := u8x0 (d2381 v h) (neg2 b85) (neg2 b75) (neg2 b14) b4 b92 b86 (neg2 b1)
  have b138 : v 138 := u10x2 (d2376 v h) b121 b104 (neg2 b85) (neg2 b75) (neg2 b14) b4 b92 b86 (neg2 b1)
  have b58 : ¬ v 58 := u5x0 (d2382 v h) (neg2 b138) (neg2 b75) (neg2 b5) (neg2 b1)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  have b91 : ¬ v 91 := u5x0 (d2273 v h) (neg2 b57) (neg2 b53) (neg2 b14) (neg2 b85)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b21 : ¬ v 21 := u4x1 h.g1.c276 (neg2 b20) (neg2 b26) (neg2 b27)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : ¬ v 56 := u3x1 h.g6.c870 (neg2 b138) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d2384 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 14 ∨ v 4 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u5x0 (d2373 v h) b4 b92 b86 (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b15 : ¬ v 15 := u8x0 (d2362 v h) (neg2 b75) (neg2 b14) (neg2 b50) b4 b92 b86 (neg2 b1)
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b85 : ¬ v 85 := u7x0 (d2383 v h) (neg2 b75) (neg2 b14) b4 b92 b86 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b51 : ¬ v 51 := u6x3 (d2110 v h) b4 (neg2 b78) b118 b101 b135
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d2385 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 5 ∨ v 4 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2279 v h) b75 b4 b2
  have b74 : v 74 := u5x1 (d2372 v h) b75 b4 b86 b2
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b52 : ¬ v 52 := u8x1 (d1218 v h) b4 b117 b100 b134 b119 b136 b102
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d2386 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b5 : v 5 := u5x0 (d2373 v h) b4 b92 b86 (neg2 b1)
  have b75 : v 75 := u5x0 (d2385 v h) (neg2 b5) b4 b86 (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b14 : ¬ v 14 := u6x1 (d2384 v h) (neg2 b75) b4 b92 b86 (neg2 b1)
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b85 : ¬ v 85 := u3x0 h.g3.c460 (neg2 b53) b14
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b78 : ¬ v 78 := u8x0 (d1805 v h) b135 b101 b118 b4 b134 b117 b100
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  exact u2x2 h.g3.c474 (neg2 b87) b78

theorem d2387 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 4 ∨ v 92 ∨ v 90 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b94 : ¬ v 94 := u5x0 (d2102 v h) (neg2 b4) (neg2 b14) (neg2 b53) (neg2 b51)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u6x0 (d2369 v h) (neg2 b81) b103 b15 b5 b90
  have b26 : ¬ v 26 := u4x2 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b27)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  exact u2x2 h.g2.c425 b57 b58

theorem d2388 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 87 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 14 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  exact u4x4 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20) (neg2 b21)

theorem d2389 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 91 ∨ ¬ v 3 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b26)
  have b57 : ¬ v 57 := u5x2 (d2364 v h) (neg2 b91) (neg2 b26) (neg2 b14) (neg2 b53)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  exact u2x2 h.g2.c425 b57 b58

theorem d2390 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 26 ∨ ¬ v 91 ∨ ¬ v 52 ∨ ¬ v 87 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 101 ∨ v 135 ∨ v 118 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b63 : ¬ v 63 := u4x0 (d1399 v h) (neg2 b57) (neg2 b88) (neg2 b91)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  have b61 : ¬ v 61 := u5x0 (d1613 v h) (neg2 b27) (neg2 b91) (neg2 b88) (neg2 b28)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b137 : ¬ v 137 := u2x0 h.g6.c858 b63
  have b15 : ¬ v 15 := u4x0 h.g1.c220 (neg2 b16) (neg2 b27) (neg2 b28)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b120 : ¬ v 120 := u2x0 h.g5.c733 b61
  have b44 : ¬ v 44 := u5x2 (d1759 v h) (neg2 b75) (neg2 b4) (neg2 b64) (neg2 b52)
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b84 : ¬ v 84 := u3x1 h.g3.c481 (neg2 b87) b44
  have b38 : ¬ v 38 := u4x3 h.g1.c166 (neg2 b3) (neg2 b4) (neg2 b37)
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b83 : ¬ v 83 := u3x1 h.g3.c480 (neg2 b87) b38
  have b70 : ¬ v 70 := u4x0 h.g6.c832 b134 b135 b136
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b102 : v 102 := u7x6 (d1187 v h) b26 b70 b101 b118 (neg2 b57) b119
  have b82 : v 82 := u2x1 h.g4.c599 (neg2 b102)
  have b33 : ¬ v 33 := u9x2 (d1429 v h) (neg2 b87) (neg2 b102) b138 b104 b121 b120 b137 b103
  have b32 : v 32 := u3x2 h.g3.c479 (neg2 b87) (neg2 b82)
  have b59 : ¬ v 59 := u3x1 h.g3.c488 (neg2 b88) b33
  have b31 : ¬ v 31 := u4x2 h.g1.c151 (neg2 b3) (neg2 b4) (neg2 b32)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  exact u3x3 h.g2.c446 (neg2 b75) (neg2 b60) b31

theorem d2391 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 52 ∨ ¬ v 87 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b26 : ¬ v 26 := u7x0 (d2389 v h) (neg2 b91) (neg2 b3) (neg2 b75) (neg2 b14) (neg2 b4) (neg2 b53)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b57 : ¬ v 57 := u14x0 (d2390 v h) b26 (neg2 b91) (neg2 b52) (neg2 b87) b138 b104 b121 b101 b135 b118 (neg2 b75) (neg2 b4) (neg2 b88)
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  exact u3x3 h.g4.c542 (neg2 b95) (neg2 b50) b9

theorem d2392 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 75 ∨ ¬ v 14 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b4 : v 4 := u4x0 (d2386 v h) b92 b86 (neg2 b1)
  have b90 : ¬ v 90 := u3x0 (d2356 v h) b86 (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b85 : ¬ v 85 := u8x0 (d2387 v h) b5 (neg2 b75) (neg2 b14) (neg2 b4) b92 b90 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b51 : ¬ v 51 := u9x0 (d2388 v h) (neg2 b87) b138 b104 b121 (neg2 b14) (neg2 b4) b92 (neg2 b88)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b91 : ¬ v 91 := u10x0 (d2391 v h) (neg2 b52) (neg2 b87) b138 b104 b121 (neg2 b75) (neg2 b14) (neg2 b4) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b15 : ¬ v 15 := u4x1 h.g1.c201 (neg2 b14) (neg2 b20) (neg2 b21)
  have b6 : ¬ v 6 := u4x1 h.g0.c126 (neg2 b4) (neg2 b20) (neg2 b21)
  exact u7x7 (d1941 v h) (neg2 b78) b15 b104 b121 b89 b138 b6

theorem d2393 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 85 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b19 : ¬ v 19 := u4x2 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b21)
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  exact u2x2 h.g2.c424 b55 b56

theorem d2394 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : ¬ v 21 := u6x0 (d2393 v h) (neg2 b85) (neg2 b5) (neg2 b75) (neg2 b4) (neg2 b1)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b121 : ¬ v 121 := u3x1 (d2378 v h) b21 (neg2 b88)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  exact u7x7 (d1523 v h) (neg2 b80) b104 b138 b121 b21 b15 (neg2 b53)

theorem d2395 (v : Nat → Prop) (h : Inputs v) : v 121 ∨ v 104 ∨ v 138 ∨ ¬ v 87 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : ¬ v 121 := fun z => rejected (Or.inl z)
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b51 : ¬ v 51 := u9x0 (d2388 v h) (neg2 b87) b138 b104 b121 (neg2 b14) (neg2 b4) b92 (neg2 b88)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b54 : ¬ v 54 := u5x3 (d1653 v h) (neg2 b75) (neg2 b14) (neg2 b52) (neg2 b4)
  have b91 : ¬ v 91 := u10x0 (d2391 v h) (neg2 b52) (neg2 b87) b138 b104 b121 (neg2 b75) (neg2 b14) (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b15 : v 15 := u7x1 (d1941 v h) (neg2 b78) b104 b121 b89 b138 b6
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d2396 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 21 ∨ ¬ v 87 ∨ ¬ v 14 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : ¬ v 80 := u3x1 h.g3.c477 (neg2 b87) b20
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2397 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 87 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b21 : v 21 := u3x0 (d2378 v h) (neg2 b121) (neg2 b88)
  have b51 : ¬ v 51 := u7x0 (d2396 v h) (neg2 b21) (neg2 b87) (neg2 b14) (neg2 b4) b92 (neg2 b88)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b6 : v 6 := u3x2 h.g5.c743 (neg2 b121) (neg2 b52)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d2398 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 27 ∨ v 95 ∨ ¬ v 87 ∨ ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b94 : ¬ v 94 := u5x0 (d2102 v h) (neg2 b4) (neg2 b14) (neg2 b53) (neg2 b51)
  have b26 : ¬ v 26 := u4x2 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b27)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2399 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 87 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b60 : v 60 := u2x1 h.g5.c616 (neg2 b104)
  have b58 : ¬ v 58 := u5x0 (d2380 v h) (neg2 b104) (neg2 b75) (neg2 b5) (neg2 b1)
  have b95 : ¬ v 95 := u4x1 (d2275 v h) (neg2 b60) (neg2 b75) (neg2 b1)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b51 : ¬ v 51 := u7x0 (d2398 v h) (neg2 b27) b95 (neg2 b87) (neg2 b14) (neg2 b4) (neg2 b88)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b6 : v 6 := u3x2 h.g5.c618 (neg2 b104) (neg2 b52)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d2400 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 14 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u4x0 (d2386 v h) b92 b86 (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b5 : v 5 := u6x0 (d2392 v h) (neg2 b75) (neg2 b14) b92 b86 (neg2 b1)
  have b85 : ¬ v 85 := u7x0 (d2394 v h) (neg2 b5) (neg2 b75) (neg2 b14) (neg2 b4) b92 (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b121 : ¬ v 121 := u8x0 (d2397 v h) (neg2 b87) (neg2 b5) (neg2 b75) (neg2 b14) (neg2 b4) b92 (neg2 b1)
  have b104 : ¬ v 104 := u7x0 (d2399 v h) (neg2 b87) (neg2 b5) (neg2 b75) (neg2 b14) (neg2 b4) (neg2 b1)
  have b138 : v 138 := u10x2 (d2395 v h) b121 b104 (neg2 b87) (neg2 b5) (neg2 b75) (neg2 b14) (neg2 b4) b92 (neg2 b1)
  have b64 : v 64 := u2x1 h.g6.c866 (neg2 b138)
  have b58 : ¬ v 58 := u5x0 (d2382 v h) (neg2 b138) (neg2 b75) (neg2 b5) (neg2 b1)
  have b95 : ¬ v 95 := u4x1 (d2004 v h) (neg2 b64) (neg2 b75) (neg2 b1)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b51 : ¬ v 51 := u7x0 (d2398 v h) (neg2 b27) b95 (neg2 b87) (neg2 b14) (neg2 b4) (neg2 b88)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b6 : v 6 := u3x2 h.g6.c868 (neg2 b138) (neg2 b52)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d2401 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 75 ∨ ¬ v 14 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b74 : ¬ v 74 := u5x0 (d1687 v h) (neg2 b14) (neg2 b4) (neg2 b53) (neg2 b51)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b121 : ¬ v 121 := u3x1 (d2378 v h) b21 (neg2 b88)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  exact u7x7 (d1523 v h) (neg2 b80) b104 b138 b121 b21 b15 (neg2 b53)

theorem d2402 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : v 4 := u4x0 (d2386 v h) b92 b86 (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b75 : ¬ v 75 := u5x0 (d2400 v h) (neg2 b14) b92 b86 (neg2 b1)
  have b51 : ¬ v 51 := u6x0 (d2401 v h) b75 (neg2 b14) (neg2 b4) b92 (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b94 : ¬ v 94 := u5x1 (d2183 v h) (neg2 b53) (neg2 b74) (neg2 b49) (neg2 b1)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b91 : ¬ v 91 := u5x0 (d2144 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b23 : ¬ v 23 := u4x3 h.g0.c128 (neg2 b4) (neg2 b10) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b56 : ¬ v 56 := u4x2 (d1780 v h) b23 b94 (neg2 b80)
  exact u2x2 h.g2.c424 b55 b56

theorem d2403 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 51 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 90 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b96 : v 96 := u6x1 (d2106 v h) (neg2 b91) (neg2 b88) (neg2 b51) (neg2 b75) (neg2 b1)
  have b15 : ¬ v 15 := u5x2 (d2015 v h) (neg2 b91) (neg2 b51) (neg2 b53) (neg2 b6)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  have b27 : v 27 := u6x0 (d2369 v h) (neg2 b81) b103 b15 b5 b90
  exact u4x4 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d2404 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 92 ∨ v 90 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b91 : ¬ v 91 := u8x0 (d2403 v h) (neg2 b51) b5 (neg2 b75) (neg2 b87) (neg2 b4) b90 (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b21 : ¬ v 21 := u4x3 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b15 : v 15 := u7x5 (d1523 v h) (neg2 b80) b104 b138 b121 b21 (neg2 b53)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b94 : ¬ v 94 := u5x0 (d2047 v h) (neg2 b15) (neg2 b53) (neg2 b51) (neg2 b6)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g0.c128 (neg2 b4) (neg2 b20) (neg2 b23)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u3x3 h.g4.c551 (neg2 b96) (neg2 b78) b10

theorem d2405 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 91 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 89 ∨ ¬ v 78 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b15 : v 15 := u7x1 (d1941 v h) (neg2 b78) b104 b121 b89 b138 b6
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b139 : ¬ v 139 := u3x0 h.g6.c876 (neg2 b78) b6
  have b63 : ¬ v 63 := u4x0 (d1278 v h) (neg2 b91) (neg2 b15) (neg2 b88)
  have b33 : ¬ v 33 := u9x8 (d1279 v h) (neg2 b91) (neg2 b88) b122 b105 b121 b104 b139 b138
  have b137 : ¬ v 137 := u2x0 h.g6.c858 b63
  have b59 : ¬ v 59 := u3x1 h.g3.c488 (neg2 b88) b33
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b120 : v 120 := u8x4 (d1086 v h) (neg2 b78) b121 b138 b104 b103 b6 b137
  have b61 : v 61 := u2x1 h.g5.c733 (neg2 b120)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g1.c250 (neg2 b15) (neg2 b16) (neg2 b39) (neg2 b40)

theorem d2406 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u4x3 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b26)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  exact u2x2 h.g2.c425 b57 b58

theorem d2407 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 52 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 89 ∨ ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b6 : v 6 := u8x0 (d2405 v h) (neg2 b91) b138 b104 b121 b89 (neg2 b78) (neg2 b88)
  have b26 : ¬ v 26 := u6x0 (d2406 v h) (neg2 b6) (neg2 b3) (neg2 b75) (neg2 b4) (neg2 b88)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b57 : ¬ v 57 := u14x0 (d2390 v h) b26 (neg2 b91) (neg2 b52) (neg2 b87) b138 b104 b121 b101 b135 b118 (neg2 b75) (neg2 b4) (neg2 b88)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  exact u4x4 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3) (neg2 b10)

theorem d2408 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 92 ∨ v 90 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b51 : ¬ v 51 := u8x0 (d2404 v h) b5 (neg2 b75) (neg2 b87) (neg2 b4) b92 b90 (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b91 : ¬ v 91 := u10x0 (d2407 v h) (neg2 b52) b138 b104 b121 b89 (neg2 b75) (neg2 b87) (neg2 b4) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b6 : ¬ v 6 := u4x1 h.g0.c126 (neg2 b4) (neg2 b20) (neg2 b21)
  have b15 : v 15 := u7x1 (d1941 v h) (neg2 b78) b104 b121 b89 b138 b6
  have b94 : ¬ v 94 := u5x0 (d2148 v h) (neg2 b21) (neg2 b55) (neg2 b15) (neg2 b53)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b23 : ¬ v 23 := u4x3 h.g0.c128 (neg2 b4) (neg2 b10) (neg2 b20)
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  have b96 : ¬ v 96 := u3x0 h.g4.c553 (neg2 b80) b23
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2409 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 121 ∨ v 138 ∨ v 104 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b96 : v 96 := u6x1 (d2106 v h) (neg2 b91) (neg2 b88) (neg2 b51) (neg2 b75) (neg2 b1)
  have b15 : ¬ v 15 := u5x2 (d2015 v h) (neg2 b91) (neg2 b51) (neg2 b53) (neg2 b6)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  have b27 : v 27 := u7x1 (d2375 v h) (neg2 b81) b121 b104 b138 b15 (neg2 b53)
  exact u4x4 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d2410 (v : Nat → Prop) (h : Inputs v) : v 121 ∨ v 138 ∨ v 104 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : ¬ v 121 := fun z => rejected (Or.inl z)
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b91 : ¬ v 91 := u9x0 (d2409 v h) b121 b138 b104 (neg2 b51) (neg2 b75) (neg2 b87) (neg2 b4) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b21 : ¬ v 21 := u4x3 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b15 : v 15 := u7x5 (d1523 v h) (neg2 b80) b104 b138 b121 b21 (neg2 b53)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b94 : ¬ v 94 := u5x0 (d2047 v h) (neg2 b15) (neg2 b53) (neg2 b51) (neg2 b6)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g0.c128 (neg2 b4) (neg2 b20) (neg2 b23)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u3x3 h.g4.c551 (neg2 b96) (neg2 b78) b10

theorem d2411 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b21 : v 21 := u3x0 (d2378 v h) (neg2 b121) (neg2 b88)
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b80 : ¬ v 80 := u3x1 h.g3.c477 (neg2 b87) b20
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b96 : v 96 := u6x1 (d2106 v h) (neg2 b91) (neg2 b88) (neg2 b51) (neg2 b75) (neg2 b1)
  have b57 : ¬ v 57 := u5x1 (d2021 v h) (neg2 b91) (neg2 b51) (neg2 b88) (neg2 b6)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  have b27 : v 27 := u3x2 h.g5.c746 (neg2 b121) (neg2 b58)
  exact u4x4 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d2412 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 51 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b58 : ¬ v 58 := u5x0 (d2382 v h) (neg2 b138) (neg2 b75) (neg2 b5) (neg2 b1)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b91 : ¬ v 91 := u5x0 (d2021 v h) (neg2 b57) (neg2 b51) (neg2 b88) (neg2 b6)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b21 : ¬ v 21 := u4x3 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : ¬ v 56 := u3x1 h.g6.c870 (neg2 b138) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d2413 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b121 : ¬ v 121 := u7x0 (d2411 v h) (neg2 b51) (neg2 b75) (neg2 b87) (neg2 b4) b92 (neg2 b1)
  have b138 : ¬ v 138 := u8x0 (d2412 v h) (neg2 b51) (neg2 b5) (neg2 b75) (neg2 b87) (neg2 b4) b92 (neg2 b1)
  have b104 : v 104 := u9x2 (d2410 v h) b121 b138 (neg2 b51) (neg2 b75) (neg2 b87) (neg2 b4) b92 (neg2 b1)
  have b58 : ¬ v 58 := u5x0 (d2380 v h) (neg2 b104) (neg2 b75) (neg2 b5) (neg2 b1)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b91 : ¬ v 91 := u5x0 (d2021 v h) (neg2 b57) (neg2 b51) (neg2 b88) (neg2 b6)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b21 : ¬ v 21 := u4x3 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : ¬ v 56 := u3x1 h.g5.c620 (neg2 b104) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d2414 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 92 ∨ v 90 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b5 : v 5 := u7x0 (d2408 v h) (neg2 b75) (neg2 b87) (neg2 b4) b92 b90 (neg2 b1)
  have b51 : ¬ v 51 := u7x0 (d2413 v h) (neg2 b5) (neg2 b75) (neg2 b87) (neg2 b4) b92 (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b139 : ¬ v 139 := u3x0 h.g6.c876 (neg2 b78) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b91 : ¬ v 91 := u8x1 (d2405 v h) b6 b138 b104 b121 b89 (neg2 b78) (neg2 b88)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b94 : ¬ v 94 := u5x0 (d2148 v h) (neg2 b21) (neg2 b55) (neg2 b15) (neg2 b53)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b23 : ¬ v 23 := u4x3 h.g0.c128 (neg2 b4) (neg2 b10) (neg2 b20)
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  have b96 : ¬ v 96 := u3x0 h.g4.c553 (neg2 b80) b23
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2415 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 74 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d2416 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b90 : ¬ v 90 := u3x0 (d2356 v h) b86 (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b4 : v 4 := u4x0 (d2386 v h) b92 b86 (neg2 b1)
  have b14 : ¬ v 14 := u4x0 (d2402 v h) b92 b86 (neg2 b1)
  have b85 : ¬ v 85 := u3x0 h.g3.c460 (neg2 b53) b14
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b75 : ¬ v 75 := u6x0 (d2414 v h) (neg2 b87) (neg2 b4) b92 b90 (neg2 b1)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b63 : ¬ v 63 := u4x0 (d1631 v h) (neg2 b88) (neg2 b1) (neg2 b74)
  have b103 : ¬ v 103 := u3x0 (d989 v h) (neg2 b88) (neg2 b74)
  have b94 : ¬ v 94 := u5x1 (d2183 v h) (neg2 b53) (neg2 b74) (neg2 b49) (neg2 b1)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b91 : ¬ v 91 := u5x0 (d2144 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b137 : ¬ v 137 := u2x0 h.g6.c858 b63
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b51 : ¬ v 51 := u3x0 (d2415 v h) (neg2 b74) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b23 : ¬ v 23 := u4x3 h.g0.c128 (neg2 b4) (neg2 b10) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20)
  have b56 : ¬ v 56 := u4x2 (d1780 v h) b23 b94 (neg2 b80)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d2417 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 81 ∨ ¬ v 85 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : ¬ v 58 := u5x1 (d2003 v h) (neg2 b81) b26 (neg2 b51) b4
  exact u2x2 h.g2.c425 b57 b58

theorem d2418 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 75 ∨ ¬ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  exact u4x4 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b25) (neg2 b28)

theorem d2419 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 75 ∨ ¬ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  exact u4x4 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3) (neg2 b8)

theorem d2420 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 51 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 45 ∨ ¬ v 63 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  have b78 : ¬ v 78 := u6x1 (d2110 v h) b4 b118 (neg2 b51) b101 b135
  have b44 : ¬ v 44 := u4x2 h.g2.c366 (neg2 b26) (neg2 b27) (neg2 b45)
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : ¬ v 85 := u3x0 h.g3.c465 (neg2 b63) b44
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d2421 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b92 : v 92 := u3x0 (d2416 v h) b86 (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b64 : ¬ v 64 := u4x0 (d2112 v h) (neg2 b92) (neg2 b75) (neg2 b1)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b58 : ¬ v 58 := u4x0 (d2418 v h) (neg2 b75) (neg2 b92) (neg2 b1)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b52 : ¬ v 52 := u4x0 (d2419 v h) (neg2 b75) (neg2 b92) (neg2 b1)
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b4 : v 4 := u10x0 (d2420 v h) (neg2 b51) (neg2 b27) (neg2 b57) (neg2 b45) (neg2 b63) b101 b135 b118 b86
  have b44 : ¬ v 44 := u4x2 h.g1.c186 (neg2 b4) (neg2 b6) (neg2 b45)
  have b26 : ¬ v 26 := u4x2 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b27)
  have b85 : ¬ v 85 := u3x0 h.g3.c465 (neg2 b63) b44
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g1.c191 (neg2 b6) (neg2 b10) (neg2 b45) (neg2 b47)

theorem d2422 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u3x0 (d2421 v h) b86 (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b74 : v 74 := u5x1 (d2372 v h) b75 b4 b86 b2
  have b5 : ¬ v 5 := u5x1 (d2385 v h) b75 b4 b86 (neg2 b1)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  exact u3x3 h.g3.c484 (neg2 b88) (neg2 b49) b5

theorem d2423 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  exact u4x4 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d2424 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b4 : v 4 := u3x0 (d2422 v h) b86 (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2421 v h) b86 (neg2 b1)
  have b92 : v 92 := u3x0 (d2416 v h) b86 (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b74 : ¬ v 74 := u3x1 (d2415 v h) (neg2 b51) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b87 : ¬ v 87 := u3x0 h.g3.c475 (neg2 b77) b2
  have b49 : ¬ v 49 := u4x3 (d956 v h) b2 b86 (neg2 b77)
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b94 : ¬ v 94 := u5x0 (d2102 v h) (neg2 b4) (neg2 b14) (neg2 b53) (neg2 b51)
  have b57 : ¬ v 57 := u5x0 (d2423 v h) (neg2 b85) (neg2 b6) (neg2 b4) (neg2 b88)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  have b81 : ¬ v 81 := u4x2 (d1409 v h) b25 (neg2 b58) b74
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u4x4 h.g1.c171 (neg2 b4) (neg2 b6) (neg2 b38) (neg2 b39)

theorem d2425 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b92 : v 92 := u3x0 (d2416 v h) b86 (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2421 v h) b86 (neg2 b1)
  have b4 : v 4 := u3x0 (d2422 v h) b86 (neg2 b1)
  have b51 : ¬ v 51 := u3x0 (d2424 v h) b86 (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b63 : ¬ v 63 := u4x0 (d1631 v h) (neg2 b88) (neg2 b1) (neg2 b74)
  have b103 : ¬ v 103 := u3x0 (d989 v h) (neg2 b88) (neg2 b74)
  have b94 : ¬ v 94 := u5x1 (d2183 v h) (neg2 b53) (neg2 b74) (neg2 b49) (neg2 b1)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b137 : ¬ v 137 := u2x0 h.g6.c858 b63
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b95 : ¬ v 95 := u4x0 (d1505 v h) (neg2 b92) (neg2 b52) (neg2 b64)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  have b58 : ¬ v 58 := u5x3 (d1280 v h) (neg2 b92) (neg2 b4) (neg2 b26) (neg2 b52)
  have b27 : ¬ v 27 := u4x3 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  exact u3x3 h.g3.c487 (neg2 b88) (neg2 b57) b27

theorem d2426 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 74 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b86 : v 86 := u2x0 (d2425 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u5x5 (d1740 v h) (neg2 b88) (neg2 b1) (neg2 b37) (neg2 b61) (neg2 b49)

theorem d2427 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 74 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b61 : ¬ v 61 := u3x0 (d2426 v h) (neg2 b74) (neg2 b1)
  have b114 : ¬ v 114 := u2x0 h.g5.c683 b61
  have b86 : v 86 := u2x0 (d2425 v h) (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b33 : ¬ v 33 := u5x0 (d1558 v h) (neg2 b86) (neg2 b74) (neg2 b5) (neg2 b1)
  have b59 : ¬ v 59 := u3x1 h.g3.c488 (neg2 b88) b33
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b63 : ¬ v 63 := u4x0 (d1631 v h) (neg2 b88) (neg2 b1) (neg2 b74)
  have b131 : ¬ v 131 := u2x0 h.g6.c808 b63
  have b19 : v 19 := u6x0 (d1305 v h) b97 (neg2 b80) b131 b114 (neg2 b74)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b104 : v 104 := u7x1 (d1523 v h) (neg2 b80) b138 b121 b21 b15 (neg2 b53)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  exact u3x3 h.g5.c620 (neg2 b104) (neg2 b56) b21

theorem d2428 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b86 : v 86 := u2x0 (d2425 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b63 : ¬ v 63 := u4x0 (d1631 v h) (neg2 b88) (neg2 b1) (neg2 b74)
  have b33 : ¬ v 33 := u5x0 (d1558 v h) (neg2 b86) (neg2 b74) (neg2 b5) (neg2 b1)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b59 : ¬ v 59 := u3x1 h.g3.c488 (neg2 b88) b33
  have b91 : ¬ v 91 := u5x0 (d2144 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b80 : ¬ v 80 := u3x0 (d2427 v h) (neg2 b74) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u5x5 (d1444 v h) (neg2 b60) (neg2 b86) (neg2 b46) (neg2 b92) (neg2 b44)

theorem d2430 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b86 : v 86 := u2x0 (d2425 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b74 : ¬ v 74 := u2x0 (d2428 v h) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b33) (neg2 b34)

theorem d2431 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b86 : v 86 := u2x0 (d2425 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b74 : ¬ v 74 := u2x0 (d2428 v h) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b31 : ¬ v 31 := u4x2 h.g0.c62 (neg2 b1) (neg2 b5) (neg2 b33)
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b4 : v 4 := u4x3 (d1806 v h) b2 b74 (neg2 b86)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b84 : ¬ v 84 := u4x3 (d1140 v h) (neg2 b93) (neg2 b1) (neg2 b76)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b121 : ¬ v 121 := u3x1 (d2378 v h) b21 (neg2 b88)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b83 : ¬ v 83 := u7x0 (d1386 v h) (neg2 b88) (neg2 b20) (neg2 b93) (neg2 b5) (neg2 b76) (neg2 b86)
  have b3 : ¬ v 3 := u4x0 h.g0.c121 (neg2 b4) (neg2 b19) (neg2 b20)
  have b15 : v 15 := u7x5 (d1523 v h) (neg2 b80) b104 b138 b121 b21 (neg2 b53)
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b132 : ¬ v 132 := u3x0 h.g6.c818 (neg2 b52) b3
  have b115 : ¬ v 115 := u3x0 h.g5.c693 (neg2 b52) b3
  have b13 : ¬ v 13 := u4x2 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b15)
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b65 : v 65 := u3x0 h.g2.c429 b66 b67
  exact u4x4 h.g4.c557 (neg2 b65) b97 b98 b99

theorem d2432 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected z)
  have b2 : ¬ v 2 := u2x0 (d2204 v h) (neg2 b1)
  have b88 : v 88 := u2x0 (d2345 v h) (neg2 b1)
  have b86 : v 86 := u2x0 (d2425 v h) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b74 : ¬ v 74 := u2x0 (d2428 v h) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b91 : ¬ v 91 := u2x0 (d2430 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d2431 v h) (neg2 b1)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b81 : ¬ v 81 := u3x1 h.g3.c453 (neg2 b76) b25
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u5x5 (d1494 v h) (neg2 b49) (neg2 b35) (neg2 b94) (neg2 b33) (neg2 b88)

theorem d2433 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 114 ∨ ¬ v 53 ∨ ¬ v 79 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b116 : ¬ v 116 := u3x0 h.g5.c702 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  exact u8x8 (d1532 v h) b13 b114 b99 b133 b116 b1 (neg2 b53) (neg2 b50)

theorem d2434 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 91 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 79 ∨ ¬ v 75 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b61 : ¬ v 61 := u4x0 (d1971 v h) (neg2 b91) (neg2 b53) (neg2 b85)
  have b57 : ¬ v 57 := u5x1 (d2273 v h) (neg2 b91) (neg2 b53) (neg2 b14) (neg2 b85)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b94 : ¬ v 94 := u4x1 (d2089 v h) (neg2 b91) (neg2 b53) (neg2 b51)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b114 : ¬ v 114 := u2x0 h.g5.c683 b61
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b63 : ¬ v 63 := u5x0 (d1931 v h) (neg2 b16) (neg2 b91) (neg2 b85) (neg2 b14)
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b13 : v 13 := u5x0 (d2433 v h) b114 (neg2 b53) (neg2 b79) (neg2 b50)
  have b81 : ¬ v 81 := u7x1 (d2214 v h) (neg2 b58) (neg2 b13) (neg2 b14) (neg2 b51) b4 (neg2 b75)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b41 : v 41 := u3x2 h.g4.c547 (neg2 b95) (neg2 b62)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g2.c409 (neg2 b37) (neg2 b41) (neg2 b43) (neg2 b47)

theorem d2435 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 85 ∨ ¬ v 14 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u4x2 h.g1.c257 (neg2 b13) (neg2 b15) (neg2 b45)
  have b44 : ¬ v 44 := u4x2 h.g1.c261 (neg2 b14) (neg2 b15) (neg2 b45)
  have b64 : ¬ v 64 := u3x1 h.g3.c448 (neg2 b75) b43
  have b63 : ¬ v 63 := u3x1 h.g3.c465 (neg2 b85) b44
  exact u2x2 h.g2.c428 b63 b64

theorem d2436 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 114 ∨ v 131 ∨ v 97 ∨ ¬ v 13 ∨ ¬ v 85 ∨ ¬ v 14 ∨ ¬ v 90 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b39 : ¬ v 39 := u6x0 (d2206 v h) (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b85) (neg2 b75)
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b45 : ¬ v 45 := u6x0 (d2435 v h) (neg2 b15) (neg2 b13) (neg2 b85) (neg2 b14) (neg2 b75)
  have b84 : ¬ v 84 := u3x1 h.g3.c506 (neg2 b90) b45
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b99 : v 99 := u8x1 (d1417 v h) b1 b133 b131 b116 (neg2 b50) b97 b114
  have b82 : v 82 := u2x1 h.g4.c574 (neg2 b99)
  have b33 : v 33 := u3x2 h.g3.c504 (neg2 b90) (neg2 b82)
  have b31 : ¬ v 31 := u4x2 h.g1.c227 (neg2 b13) (neg2 b15) (neg2 b33)
  have b32 : ¬ v 32 := u4x2 h.g1.c231 (neg2 b14) (neg2 b15) (neg2 b33)
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b59 : ¬ v 59 := u3x1 h.g3.c463 (neg2 b85) b32
  exact u2x2 h.g2.c426 b59 b60

theorem d2437 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 15 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  have b27 : ¬ v 27 := u5x2 (d2215 v h) (neg2 b91) (neg2 b57) (neg2 b6) (neg2 b51)
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2438 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 17 ∨ ¬ v 95 ∨ ¬ v 13 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g1.c259 (neg2 b13) (neg2 b17) (neg2 b43) (neg2 b47)

theorem d2439 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 90 ∨ v 76 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b53 : ¬ v 53 := u7x0 (d2434 v h) (neg2 b91) (neg2 b85) (neg2 b51) (neg2 b79) (neg2 b75) b4
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b74 : ¬ v 74 := u3x0 h.g2.c436 (neg2 b55) b19
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b15 : ¬ v 15 := u9x0 (d2436 v h) b114 b131 b97 (neg2 b13) (neg2 b85) (neg2 b14) (neg2 b90) (neg2 b75)
  have b80 : ¬ v 80 := u7x6 (d1318 v h) b19 b97 b131 b114 b1 b74
  have b94 : ¬ v 94 := u8x1 (d2283 v h) (neg2 b79) (neg2 b51) (neg2 b55) b104 b138 b121 b15
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b57 : ¬ v 57 := u8x0 (d2437 v h) b15 (neg2 b91) (neg2 b51) (neg2 b79) b138 b104 b121
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b81 : ¬ v 81 := u7x1 (d2214 v h) (neg2 b58) (neg2 b13) (neg2 b14) (neg2 b51) b4 (neg2 b75)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b64 : ¬ v 64 := u5x0 (d2438 v h) (neg2 b17) (neg2 b95) (neg2 b13) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b61 : ¬ v 61 := u8x0 (d1199 v h) (neg2 b17) (neg2 b63) b93 (neg2 b85) (neg2 b9) b76 (neg2 b54)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b41 : v 41 := u3x2 h.g4.c547 (neg2 b95) (neg2 b62)
  exact u4x4 h.g1.c244 (neg2 b13) (neg2 b17) (neg2 b37) (neg2 b41)

theorem d2440 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 90 ∨ v 76 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b91 : ¬ v 91 := u10x0 (d2439 v h) (neg2 b85) (neg2 b51) (neg2 b90) b76 b138 b104 b121 (neg2 b75) b4
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b15 : ¬ v 15 := u8x1 (d2205 v h) (neg2 b80) (neg2 b14) b134 b117 b100 (neg2 b85) (neg2 b90)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b53 : ¬ v 53 := u6x1 (d1260 v h) b15 (neg2 b79) b121 b138 b104
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b74 : ¬ v 74 := u3x0 h.g2.c436 (neg2 b55) b19
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  exact u7x7 (d1318 v h) b19 b97 b131 b114 b1 b74 (neg2 b80)

theorem d2441 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 6 ∨ ¬ v 78 ∨ ¬ v 51 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b91 : ¬ v 91 := u5x0 (d2015 v h) (neg2 b51) (neg2 b15) (neg2 b53) (neg2 b6)
  have b93 : ¬ v 93 := u5x0 (d2016 v h) (neg2 b78) (neg2 b15) (neg2 b79) (neg2 b6)
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d2442 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 78 ∨ ¬ v 51 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b116 : ¬ v 116 := u3x0 h.g5.c701 (neg2 b78) b3
  have b99 : ¬ v 99 := u3x0 h.g4.c576 (neg2 b78) b3
  have b133 : ¬ v 133 := u3x0 h.g6.c826 (neg2 b78) b3
  exact u8x8 (d1417 v h) b1 b99 b133 b131 b116 (neg2 b50) b97 b114

theorem d2443 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 90 ∨ v 76 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b85 : ¬ v 85 := u10x0 (d2440 v h) (neg2 b51) (neg2 b90) b76 b138 b104 b121 (neg2 b75) b92 b4
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b53 : ¬ v 53 := u9x0 (d2441 v h) (neg2 b6) (neg2 b78) (neg2 b51) (neg2 b79) b138 b104 b121 b92
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b96 : ¬ v 96 := u5x0 (d2255 v h) (neg2 b13) (neg2 b79) (neg2 b3) (neg2 b78)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b94 : ¬ v 94 := u8x0 (d2295 v h) (neg2 b51) b15 (neg2 b6) (neg2 b87) (neg2 b79) b92 (neg2 b75)
  have b26 : v 26 := u5x1 (d2041 v h) (neg2 b87) b94 (neg2 b51) b4
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  exact u3x3 h.g2.c445 (neg2 b75) (neg2 b58) b25

theorem d2444 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b13 : ¬ v 13 := u4x2 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b15)
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b116 : ¬ v 116 := u3x0 h.g5.c702 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  exact u8x8 (d1532 v h) b13 b114 b99 b133 b116 b1 (neg2 b53) (neg2 b50)

theorem d2445 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 15 ∨ ¬ v 91 ∨ ¬ v 13 ∨ ¬ v 78 ∨ ¬ v 3 ∨ ¬ v 52 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b26 : v 26 := u5x1 (d2182 v h) b4 (neg2 b57) (neg2 b52) b86
  have b94 : v 94 := u7x0 (d2224 v h) b95 (neg2 b13) (neg2 b3) (neg2 b52) (neg2 b78) (neg2 b79)
  exact u13x13 (d2222 v h) (neg2 b91) (neg2 b26) (neg2 b94) b15 (neg2 b78) b4 (neg2 b79) b101 b135 b138 b104 b121 b118

theorem d2446 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 5 ∨ v 92 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b77 : ¬ v 77 := u4x2 (d1223 v h) b5 (neg2 b50) b88
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b51 : ¬ v 51 := u10x0 (d2443 v h) (neg2 b90) b76 b138 b104 b121 (neg2 b75) b92 b4 b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b14 : v 14 := u4x2 (d1889 v h) (neg2 b79) b85 b4
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b53 : ¬ v 53 := u8x0 (d2444 v h) (neg2 b6) (neg2 b3) (neg2 b79) b138 b104 b121 (neg2 b50)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b91 : v 91 := u7x0 (d2223 v h) (neg2 b13) (neg2 b3) (neg2 b52) (neg2 b78) (neg2 b79) b92
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b58 : v 58 := u13x0 (d2445 v h) b15 (neg2 b91) (neg2 b13) (neg2 b78) (neg2 b3) (neg2 b52) (neg2 b79) b138 b104 b121 b4 b86
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25)
  have b57 : ¬ v 57 := u5x2 (d2182 v h) b4 b26 (neg2 b52) b86
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b95 : v 95 := u7x1 (d2224 v h) b94 (neg2 b13) (neg2 b3) (neg2 b52) (neg2 b78) (neg2 b79)
  have b17 : ¬ v 17 := u4x3 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b13)
  exact u3x3 h.g4.c544 (neg2 b95) (neg2 b54) b17

theorem d2448 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 53 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u5x5 (d1039 v h) (neg2 b53) (neg2 b7) (neg2 b91) (neg2 b85) (neg2 b2)

theorem d2449 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 54 ∨ ¬ v 53 ∨ v 97 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b115 : ¬ v 115 := u3x0 h.g5.c694 (neg2 b54) b13
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b98 : ¬ v 98 := u3x0 h.g4.c569 (neg2 b54) b13
  have b77 : ¬ v 77 := u8x2 (d1322 v h) b13 b97 (neg2 b53) b98 b132 b115 b1
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  exact u2x2 h.g3.c449 (neg2 b76) b77

theorem d2450 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 80 ∨ ¬ v 53 ∨ ¬ v 85 ∨ v 134 ∨ v 117 ∨ v 100 ∨ v 131 ∨ v 97 ∨ v 114 ∨ v 75 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b90 : ¬ v 90 := u8x7 (d2205 v h) (neg2 b80) (neg2 b15) (neg2 b14) b134 b117 b100 (neg2 b85)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b13 : v 13 := u5x0 (d2449 v h) (neg2 b54) (neg2 b53) b97 b75
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b74 : ¬ v 74 := u3x0 h.g2.c436 (neg2 b55) b19
  exact u7x7 (d1318 v h) b19 b97 b131 b114 b1 b74 (neg2 b80)

theorem d2451 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 14 ∨ ¬ v 53 ∨ v 131 ∨ v 97 ∨ v 114 ∨ v 75 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  exact u6x6 (d1305 v h) b19 b97 (neg2 b80) b131 b114 (neg2 b74)

theorem d2452 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 2 ∨ ¬ v 85 ∨ v 134 ∨ v 117 ∨ v 100 ∨ v 75 ∨ v 5 ∨ v 92 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b91 : ¬ v 91 := u5x0 (d2448 v h) (neg2 b53) (neg2 b2) (neg2 b85) (neg2 b49)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b15 : ¬ v 15 := u12x0 (d2450 v h) (neg2 b80) (neg2 b53) (neg2 b85) b134 b117 b100 b131 b97 b114 b75 b88
  have b90 : ¬ v 90 := u10x0 (d2451 v h) (neg2 b20) (neg2 b80) (neg2 b14) (neg2 b53) b131 b97 b114 b75 b5
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b77 : ¬ v 77 := u5x3 (d1217 v h) b5 b15 (neg2 b49) (neg2 b54)
  have b13 : v 13 := u5x0 (d2449 v h) (neg2 b54) (neg2 b53) b97 b75
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  exact u6x6 (d1305 v h) b19 b97 (neg2 b80) b131 b114 (neg2 b74)

theorem d2453 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 20 ∨ ¬ v 55 ∨ ¬ v 54 ∨ ¬ v 51 ∨ v 75 ∨ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b98 : ¬ v 98 := u3x0 h.g4.c569 (neg2 b54) b13
  exact u7x7 (d1768 v h) b13 b1 (neg2 b79) (neg2 b54) b76 b132 b98

theorem d2454 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 19 ∨ ¬ v 91 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 49 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b26 : v 26 := u4x0 (d2417 v h) (neg2 b81) (neg2 b85) b4
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b57 : ¬ v 57 := u5x1 (d2052 v h) (neg2 b91) (neg2 b26) (neg2 b49) (neg2 b2)
  have b58 : ¬ v 58 := u5x3 (d1590 v h) b25 b1 (neg2 b81) (neg2 b49)
  exact u2x2 h.g2.c425 b57 b58

theorem d2455 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 89 ∨ ¬ v 91 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 49 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u4x2 (d1670 v h) (neg2 b91) (neg2 b85) (neg2 b49)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b94 : ¬ v 94 := u5x0 (d2117 v h) (neg2 b55) (neg2 b85) (neg2 b49) (neg2 b2)
  have b59 : ¬ v 59 := u4x1 (d1006 v h) (neg2 b51) (neg2 b91) (neg2 b74)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b81 : ¬ v 81 := u7x0 (d2454 v h) (neg2 b19) (neg2 b91) (neg2 b2) (neg2 b85) (neg2 b49) b4
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u4x4 h.g2.c401 (neg2 b33) (neg2 b35) (neg2 b45) (neg2 b47)

theorem d2456 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 54 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ v 5 ∨ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b63 : ¬ v 63 := u4x2 (d1670 v h) (neg2 b91) (neg2 b85) (neg2 b49)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b94 : ¬ v 94 := u5x0 (d2117 v h) (neg2 b55) (neg2 b85) (neg2 b49) (neg2 b2)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b90 : ¬ v 90 := u8x0 (d2453 v h) (neg2 b20) (neg2 b55) (neg2 b54) (neg2 b51) b75 b5 b4
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b74 : ¬ v 74 := u8x0 (d2455 v h) (neg2 b89) (neg2 b91) (neg2 b2) (neg2 b85) (neg2 b51) (neg2 b49) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b99 : ¬ v 99 := u3x0 h.g4.c575 (neg2 b77) b1
  have b116 : ¬ v 116 := u3x0 h.g5.c700 (neg2 b77) b1
  have b133 : ¬ v 133 := u3x0 h.g6.c825 (neg2 b77) b1
  have b15 : v 15 := u5x1 (d1217 v h) b5 (neg2 b49) (neg2 b77) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d2137 v h) (neg2 b45) (neg2 b64) (neg2 b15) (neg2 b54)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b26 : v 26 := u4x0 (d2417 v h) (neg2 b81) (neg2 b85) b4
  have b57 : ¬ v 57 := u5x1 (d2052 v h) (neg2 b91) (neg2 b26) (neg2 b49) (neg2 b2)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b13 : ¬ v 13 := u4x0 h.g1.c212 (neg2 b15) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x2 h.g2.c362 (neg2 b25) (neg2 b27) (neg2 b45)
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  exact u8x8 (d1635 v h) b43 b133 b99 b116 b132 b1 (neg2 b64) (neg2 b49)

theorem d2457 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 54 ∨ ¬ v 51 ∨ v 103 ∨ v 120 ∨ v 137 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : ¬ v 14 := u8x7 (d2033 v h) (neg2 b90) (neg2 b54) (neg2 b20) (neg2 b80) b103 b120 b137
  exact u4x4 (d1929 v h) b14 (neg2 b79) (neg2 b51) b4

theorem d2458 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 95 ∨ ¬ v 85 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b81 : ¬ v 81 := u4x1 (d2417 v h) b26 (neg2 b85) b4
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2459 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 19 ∨ ¬ v 74 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 49 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b81 : ¬ v 81 := u5x2 (d1590 v h) b25 b1 (neg2 b58) (neg2 b49)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2460 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 47 ∨ ¬ v 95 ∨ ¬ v 45 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u4x4 h.g2.c401 (neg2 b33) (neg2 b35) (neg2 b45) (neg2 b47)

theorem d2461 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 89 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 85 ∨ ¬ v 49 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b64 : v 64 := u5x3 (d1672 v h) (neg2 b80) (neg2 b85) b1 (neg2 b74)
  have b19 : v 19 := u6x0 (d1305 v h) b97 (neg2 b80) b131 b114 (neg2 b74)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b95 : v 95 := u7x0 (d2459 v h) (neg2 b19) (neg2 b74) (neg2 b20) (neg2 b85) (neg2 b49) b4
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  have b60 : ¬ v 60 := u5x0 (d2460 v h) (neg2 b47) (neg2 b95) (neg2 b45) (neg2 b89)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u4x4 h.g1.c286 (neg2 b19) (neg2 b20) (neg2 b31) (neg2 b32)

theorem d2462 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 77 ∨ ¬ v 54 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b115 : ¬ v 115 := u3x0 h.g5.c694 (neg2 b54) b13
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b98 : ¬ v 98 := u3x0 h.g4.c569 (neg2 b54) b13
  exact u6x6 (d1154 v h) b1 (neg2 b49) b98 b115 b132 (neg2 b77)

theorem d2463 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 94 ∨ ¬ v 76 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 85 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : ¬ v 81 := u5x4 (d1285 v h) (neg2 b76) (neg2 b20) (neg2 b80) (neg2 b26)
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2464 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ v 5 ∨ v 92 ∨ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b53 : ¬ v 53 := u10x0 (d2452 v h) (neg2 b2) (neg2 b85) b134 b117 b100 b75 b5 b92 b88
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b91 : ¬ v 91 := u8x0 (d2456 v h) (neg2 b54) (neg2 b85) (neg2 b51) b75 b5 b4 b88
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b90 : ¬ v 90 := u9x0 (d2457 v h) (neg2 b20) (neg2 b80) (neg2 b54) (neg2 b51) b103 b120 b137 b4
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b74 : ¬ v 74 := u7x0 (d2461 v h) (neg2 b89) (neg2 b20) (neg2 b80) (neg2 b85) (neg2 b49) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b19 : v 19 := u7x0 (d1318 v h) b97 b131 b114 b1 b74 (neg2 b80)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b15 : v 15 := u5x1 (d1217 v h) b5 (neg2 b49) (neg2 b77) (neg2 b54)
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  have b21 : ¬ v 21 := u4x3 h.g1.c197 (neg2 b13) (neg2 b15) (neg2 b19)
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b94 : ¬ v 94 := u5x0 (d2117 v h) (neg2 b55) (neg2 b85) (neg2 b49) (neg2 b2)
  have b95 : v 95 := u7x0 (d2463 v h) b94 (neg2 b76) (neg2 b20) (neg2 b80) (neg2 b85) b4
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b27)
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  exact u8x8 (d1136 v h) b1 b131 b114 b97 b98 b115 b132 (neg2 b77)

theorem d2465 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 53 ∨ v 85 ∨ ¬ v 51 ∨ ¬ v 49 ∨ v 75 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b74 : ¬ v 74 := u4x3 (d1011 v h) (neg2 b51) (neg2 b53) (neg2 b91)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b2 : v 2 := u5x4 (d2372 v h) b75 b74 b4 b86
  have b79 : ¬ v 79 := u7x6 (d1748 v h) b75 b74 (neg2 b8) (neg2 b78) (neg2 b53) (neg2 b16)
  have b14 : ¬ v 14 := u4x2 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b16)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b54 : ¬ v 54 := u5x0 (d2037 v h) b14 (neg2 b51) b85 b4
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  exact u2x2 h.g3.c491 (neg2 b89) b54

theorem d2466 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 131 ∨ v 97 ∨ v 114 ∨ v 75 ∨ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : ¬ v 14 := u10x3 (d2451 v h) (neg2 b90) (neg2 b20) (neg2 b80) (neg2 b53) b131 b97 b114 b75 b5
  exact u4x4 (d1929 v h) b14 (neg2 b79) (neg2 b51) b4

theorem d2467 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 80 ∨ v 131 ∨ v 114 ∨ v 97 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b74 : ¬ v 74 := u6x5 (d1305 v h) b19 b97 (neg2 b80) b131 b114
  exact u7x7 (d1318 v h) b19 b97 b131 b114 b1 b74 (neg2 b80)

theorem d2468 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 51 ∨ v 5 ∨ v 92 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b75 : ¬ v 75 := u6x0 (d2446 v h) b5 b92 b4 b88 b86
  have b85 : ¬ v 85 := u7x0 (d2464 v h) (neg2 b51) b75 b5 b92 b4 b88
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b91 : ¬ v 91 := u9x0 (d2465 v h) (neg2 b53) b85 (neg2 b51) (neg2 b49) b75 b4 b88 b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b90 : ¬ v 90 := u11x0 (d2466 v h) (neg2 b20) (neg2 b80) (neg2 b53) (neg2 b51) b131 b97 b114 b75 b5 b4
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b14 : v 14 := u5x1 (d2037 v h) (neg2 b54) (neg2 b51) b85 b4
  have b13 : v 13 := u5x0 (d2449 v h) (neg2 b54) (neg2 b53) b97 b75
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  exact u5x5 (d2467 v h) b19 (neg2 b80) b131 b114 b97

theorem d2469 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 76 ∨ ¬ v 79 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b98 : ¬ v 98 := u3x0 h.g4.c569 (neg2 b54) b13
  exact u7x7 (d1768 v h) b13 b1 (neg2 b79) (neg2 b54) b76 b132 b98

theorem d2470 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 55 ∨ ¬ v 54 ∨ ¬ v 78 ∨ ¬ v 51 ∨ v 137 ∨ v 75 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b13 : v 13 := u4x0 (d2469 v h) b76 (neg2 b79) (neg2 b54)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b121 : v 121 := u9x8 (d1549 v h) (neg2 b6) (neg2 b19) b137 (neg2 b3) (neg2 b13) (neg2 b54) (neg2 b79) (neg2 b55)
  exact u3x3 h.g5.c744 (neg2 b121) (neg2 b54) b15

theorem d2471 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u4x4 h.g0.c13 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d2472 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 26 ∨ ¬ v 89 ∨ ¬ v 91 ∨ ¬ v 14 ∨ ¬ v 54 ∨ ¬ v 49 ∨ v 75 ∨ v 5 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : v 2 := u5x4 (d2372 v h) b75 b74 b4 b86
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b15 : ¬ v 15 := u7x2 (d2118 v h) (neg2 b26) (neg2 b91) (neg2 b89) (neg2 b14) (neg2 b49) (neg2 b2)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  exact u5x5 (d1217 v h) b5 b15 (neg2 b49) (neg2 b77) (neg2 b54)

theorem d2473 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 3 ∨ ¬ v 74 ∨ ¬ v 8 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g0.c138 (neg2 b3) (neg2 b8) (neg2 b25) (neg2 b28)

theorem d2474 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 101 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b44 : v 44 := u3x2 h.g4.c598 (neg2 b101) (neg2 b64)
  exact u4x4 h.g2.c366 (neg2 b26) (neg2 b27) (neg2 b44) (neg2 b45)

theorem d2475 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 14 ∨ ¬ v 54 ∨ ¬ v 87 ∨ ¬ v 51 ∨ v 75 ∨ v 5 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b90 : ¬ v 90 := u8x0 (d2470 v h) (neg2 b55) (neg2 b54) (neg2 b78) (neg2 b51) b137 b75 b5
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b94 : ¬ v 94 := u4x0 (d2471 v h) (neg2 b91) (neg2 b51) (neg2 b49)
  have b26 : v 26 := u5x1 (d2041 v h) (neg2 b87) b94 (neg2 b51) b4
  have b74 : v 74 := u11x0 (d2472 v h) (neg2 b26) (neg2 b89) (neg2 b91) (neg2 b14) (neg2 b54) (neg2 b49) b75 b5 b4 b86
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b59 : ¬ v 59 := u4x1 (d1006 v h) (neg2 b51) (neg2 b91) (neg2 b74)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b57 : ¬ v 57 := u5x0 (d2473 v h) (neg2 b3) (neg2 b74) (neg2 b8) (neg2 b91)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b32 : ¬ v 32 := u4x2 h.g2.c336 (neg2 b26) (neg2 b27) (neg2 b33)
  have b135 : ¬ v 135 := u3x0 h.g6.c847 (neg2 b60) b32
  have b118 : ¬ v 118 := u3x0 h.g5.c722 (neg2 b60) b32
  have b101 : v 101 := u8x5 (d1134 v h) b4 b119 b136 b102 b118 b135 (neg2 b51)
  have b64 : ¬ v 64 := u5x0 (d2474 v h) (neg2 b101) (neg2 b27) (neg2 b26) (neg2 b89)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  exact u4x4 h.g1.c183 (neg2 b3) (neg2 b8) (neg2 b43) (neg2 b46)

theorem d2476 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 74 ∨ ¬ v 89 ∨ ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 14 ∨ ¬ v 87 ∨ ¬ v 51 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b26 : ¬ v 26 := u6x4 (d2239 v h) (neg2 b15) (neg2 b14) (neg2 b89) (neg2 b20) (neg2 b74)
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b94 : v 94 := u5x2 (d2041 v h) (neg2 b87) b26 (neg2 b51) b4
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b23 : ¬ v 23 := u4x3 h.g0.c124 (neg2 b3) (neg2 b10) (neg2 b19)
  exact u3x3 h.g4.c537 (neg2 b94) (neg2 b55) b23

theorem d2477 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 5 ∨ v 92 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b75 : ¬ v 75 := u6x0 (d2446 v h) b5 b92 b4 b88 b86
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b85 : ¬ v 85 := u7x0 (d2464 v h) (neg2 b51) b75 b5 b92 b4 b88
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b53 : ¬ v 53 := u7x0 (d2468 v h) (neg2 b51) b5 b92 b4 b88 b86
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u5x1 (d2037 v h) (neg2 b54) (neg2 b51) b85 b4
  have b91 : ¬ v 91 := u10x0 (d2475 v h) (neg2 b14) (neg2 b54) (neg2 b87) (neg2 b51) b75 b5 b4 b88 b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b90 : ¬ v 90 := u9x0 (d2457 v h) (neg2 b20) (neg2 b80) (neg2 b54) (neg2 b51) b103 b120 b137 b4
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b77 : ¬ v 77 := u4x1 (d2462 v h) b13 (neg2 b54) (neg2 b49)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b15 : ¬ v 15 := u9x0 (d2476 v h) (neg2 b74) (neg2 b89) (neg2 b19) (neg2 b20) (neg2 b14) (neg2 b87) (neg2 b51) b4
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b6 : v 6 := u7x0 (d1103 v h) b104 b138 b121 (neg2 b51) (neg2 b78) b137
  exact u4x4 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19) (neg2 b21)

theorem d2478 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 55 ∨ ¬ v 78 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b134 : ¬ v 134 := u3x0 h.g6.c837 (neg2 b55) b20
  exact u8x8 (d2219 v h) b20 b134 (neg2 b55) (neg2 b78) b4 b101 b135 b118

theorem d2479 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 76 ∨ ¬ v 79 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b53 : ¬ v 53 := u4x2 (d1697 v h) b13 (neg2 b79) b75
  have b54 : ¬ v 54 := u4x3 (d2469 v h) b13 b76 (neg2 b79)
  exact u2x2 h.g2.c423 b53 b54

theorem d2480 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 3 ∨ ¬ v 87 ∨ ¬ v 52 ∨ v 75 ∨ v 5 ∨ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u4x0 (d2479 v h) b76 (neg2 b79) b75
  have b91 : v 91 := u7x0 (d2223 v h) (neg2 b13) (neg2 b3) (neg2 b52) (neg2 b78) (neg2 b79) b92
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b20 : v 20 := u7x0 (d2478 v h) (neg2 b55) (neg2 b78) b101 b135 b118 b4
  exact u4x4 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19) (neg2 b20)

theorem d2481 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 54 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 49 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u5x1 (d1217 v h) b5 (neg2 b49) (neg2 b77) (neg2 b54)
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  exact u4x4 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13) (neg2 b15)

end Cached8101.SixReverse
