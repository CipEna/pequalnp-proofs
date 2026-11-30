import PEqualNP.Research.L_meta_8101.L_meta_8101_ReverseSixRup03

namespace Cached8101.SixReverse

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d2482 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 20 ∨ ¬ v 19 ∨ ¬ v 74 ∨ v 102 ∨ v 119 ∨ v 136 ∨ ¬ v 52 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b14 : ¬ v 14 := u4x1 h.g1.c196 (neg2 b13) (neg2 b19) (neg2 b20)
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  exact u8x8 (d1501 v h) b14 b119 b102 b136 b4 (neg2 b53) (neg2 b52) b134

theorem d2484 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 91 ∨ ¬ v 74 ∨ ¬ v 89 ∨ v 101 ∨ v 135 ∨ v 118 ∨ ¬ v 49 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b26 : v 26 := u9x3 (d2058 v h) (neg2 b94) (neg2 b91) (neg2 b89) (neg2 b49) b101 b135 b118 b4
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  exact u4x4 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d2485 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 95 ∨ ¬ v 10 ∨ ¬ v 89 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g1.c191 (neg2 b6) (neg2 b10) (neg2 b45) (neg2 b47)

theorem d2486 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 10 ∨ ¬ v 91 ∨ ¬ v 74 ∨ ¬ v 89 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : ¬ v 64 := u5x0 (d2485 v h) (neg2 b95) (neg2 b10) (neg2 b89) (neg2 b6)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b59 : ¬ v 59 := u4x3 (d1481 v h) (neg2 b91) (neg2 b74) (neg2 b63)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u4x4 h.g1.c161 (neg2 b6) (neg2 b10) (neg2 b33) (neg2 b35)

theorem d2487 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 81 ∨ ¬ v 74 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b58 : ¬ v 58 := u5x3 (d1590 v h) b25 b1 (neg2 b81) (neg2 b49)
  exact u2x2 h.g2.c425 b57 b58

theorem d2488 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 74 ∨ ¬ v 89 ∨ ¬ v 6 ∨ ¬ v 87 ∨ ¬ v 52 ∨ ¬ v 49 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b20 : v 20 := u7x0 (d2478 v h) (neg2 b55) (neg2 b78) b101 b135 b118 b4
  have b94 : ¬ v 94 := u10x0 (d2484 v h) (neg2 b20) (neg2 b91) (neg2 b74) (neg2 b89) b101 b135 b118 (neg2 b49) b4
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b95 : ¬ v 95 := u6x0 (d2486 v h) (neg2 b10) (neg2 b91) (neg2 b74) (neg2 b89) (neg2 b6)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  have b25 : v 25 := u4x0 (d2487 v h) (neg2 b81) (neg2 b74) (neg2 b49)
  exact u4x4 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d2489 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 74 ∨ ¬ v 52 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b26 : v 26 := u5x1 (d2182 v h) b4 (neg2 b57) (neg2 b52) b86
  exact u4x4 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d2490 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 92 ∨ v 86 ∨ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b75 : ¬ v 75 := u6x0 (d2446 v h) b5 b92 b4 b88 b86
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b51 : ¬ v 51 := u6x0 (d2477 v h) b5 b92 b4 b88 b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u5x0 (d1636 v h) b1 (neg2 b78) (neg2 b49) (neg2 b52)
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b90 : ¬ v 90 := u8x0 (d2480 v h) (neg2 b3) (neg2 b87) (neg2 b52) b75 b5 b92 b4
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b77 : ¬ v 77 := u6x0 (d2481 v h) (neg2 b54) (neg2 b6) (neg2 b3) (neg2 b49) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b91 : ¬ v 91 := u8x0 (d2488 v h) (neg2 b74) (neg2 b89) (neg2 b6) (neg2 b87) (neg2 b52) (neg2 b49) b4
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b21 : ¬ v 21 := u4x3 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19)
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b15 : v 15 := u7x6 (d1427 v h) b139 b105 b122 b5 b103 b90
  have b57 : ¬ v 57 := u7x0 (d2489 v h) (neg2 b19) (neg2 b20) (neg2 b74) (neg2 b52) b4 b86
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b23 : ¬ v 23 := u4x3 h.g0.c124 (neg2 b3) (neg2 b10) (neg2 b19)
  have b17 : ¬ v 17 := u4x3 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b15)
  have b96 : ¬ v 96 := u3x0 h.g4.c553 (neg2 b80) b23
  have b95 : ¬ v 95 := u3x0 h.g4.c544 (neg2 b54) b17
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2491 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 76 ∨ ¬ v 91 ∨ ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 75 ∨ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b53 : ¬ v 53 := u7x0 (d2434 v h) (neg2 b91) (neg2 b85) (neg2 b51) (neg2 b79) (neg2 b75) b4
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b15 : ¬ v 15 := u9x0 (d2436 v h) b114 b131 b97 (neg2 b13) (neg2 b85) (neg2 b14) (neg2 b90) (neg2 b75)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u10x10 (d2443 v h) (neg2 b51) (neg2 b90) b76 b138 b104 b121 (neg2 b75) b92 b4 b86

theorem d2492 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 91 ∨ ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b85 : ¬ v 85 := u9x0 (d2491 v h) b76 (neg2 b91) (neg2 b90) (neg2 b51) (neg2 b75) b92 b4 b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b2 : v 2 := u7x6 (d2254 v h) (neg2 b50) (neg2 b78) b134 b117 b100 b4
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b94 : ¬ v 94 := u8x0 (d2295 v h) (neg2 b51) b15 (neg2 b6) (neg2 b87) (neg2 b79) b92 (neg2 b75)
  have b26 : v 26 := u5x1 (d2041 v h) (neg2 b87) b94 (neg2 b51) b4
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  exact u10x10 (d2443 v h) (neg2 b51) (neg2 b90) b76 b138 b104 b121 (neg2 b75) b92 b4 b86

theorem d2493 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 77 ∨ ¬ v 55 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  exact u6x6 (d1221 v h) b1 b114 b97 (neg2 b50) b131 (neg2 b77)

theorem d2494 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b76 : v 76 := u9x0 (d2492 v h) (neg2 b91) (neg2 b90) (neg2 b51) (neg2 b75) (neg2 b5) b92 b4 b86
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b3 : v 3 := u8x0 (d1786 v h) (neg2 b76) b115 b98 b1 b86 b132 (neg2 b77)
  have b16 : ¬ v 16 := u4x3 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b13)
  have b53 : ¬ v 53 := u3x1 h.g3.c511 (neg2 b91) b16
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b19 : v 19 := u4x0 (d2493 v h) (neg2 b77) (neg2 b55) (neg2 b50)
  have b20 : ¬ v 20 := u4x3 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19)
  have b85 : ¬ v 85 := u3x0 h.g3.c461 (neg2 b55) b20
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b2 : v 2 := u3x2 h.g3.c475 (neg2 b87) (neg2 b77)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b21 : ¬ v 21 := u4x3 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u7x7 (d2221 v h) b21 (neg2 b55) b15 (neg2 b79) b138 b104 b121

theorem d2495 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 80 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  exact u8x8 (d1417 v h) b1 b99 b133 b131 b116 (neg2 b50) b97 b114

theorem d2496 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 13 ∨ ¬ v 50 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b114 : v 114 := u5x1 (d2433 v h) b13 (neg2 b53) (neg2 b79) (neg2 b50)
  exact u3x3 h.g5.c686 (neg2 b114) (neg2 b53) b13

theorem d2497 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 79 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  exact u4x4 (d2496 v h) (neg2 b53) b13 (neg2 b50) (neg2 b79)

theorem d2498 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b91 : ¬ v 91 := u8x0 (d2494 v h) (neg2 b90) (neg2 b51) (neg2 b75) (neg2 b5) b92 b4 b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b20 : ¬ v 20 := u4x3 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19)
  have b85 : ¬ v 85 := u6x5 (d2002 v h) b20 (neg2 b80) b100 b134 b117
  exact u4x4 (d1986 v h) b20 (neg2 b80) b85 b4

theorem d2502 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 85 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 75 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b60 : ¬ v 60 := u5x0 (d2307 v h) (neg2 b9) (neg2 b95) (neg2 b89) (neg2 b5)
  have b64 : ¬ v 64 := u5x0 (d2438 v h) (neg2 b17) (neg2 b95) (neg2 b13) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g2.c397 (neg2 b32) (neg2 b34) (neg2 b44) (neg2 b46)

theorem d2503 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 60 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g2.c392 (neg2 b31) (neg2 b33) (neg2 b43) (neg2 b45)

theorem d2504 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 51 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b59 : ¬ v 59 := u4x3 (d2162 v h) (neg2 b94) (neg2 b91) (neg2 b51)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b64 : ¬ v 64 := u4x0 (d2503 v h) (neg2 b60) (neg2 b89) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g2.c323 (neg2 b20) (neg2 b23) (neg2 b44) (neg2 b47)

theorem d2505 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 114 ∨ v 131 ∨ v 97 ∨ ¬ v 81 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b99 : ¬ v 99 := u3x0 h.g4.c579 (neg2 b81) b25
  have b116 : ¬ v 116 := u3x0 h.g5.c704 (neg2 b81) b25
  have b133 : ¬ v 133 := u3x0 h.g6.c829 (neg2 b81) b25
  exact u8x8 (d1417 v h) b1 b99 b133 b131 b116 (neg2 b50) b97 b114

theorem d2506 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 15 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g1.c257 (neg2 b13) (neg2 b15) (neg2 b43) (neg2 b45)

theorem d2507 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b27 : ¬ v 27 := u4x3 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b64 : ¬ v 64 := u4x0 (d2506 v h) (neg2 b15) (neg2 b89) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g2.c367 (neg2 b26) (neg2 b28) (neg2 b44) (neg2 b46)

theorem d2508 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g2.c362 (neg2 b25) (neg2 b27) (neg2 b43) (neg2 b45)

theorem d2509 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  exact u4x4 h.g2.c332 (neg2 b25) (neg2 b27) (neg2 b31) (neg2 b33)

theorem d2510 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 81 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b15 : ¬ v 15 := u7x0 (d2507 v h) (neg2 b25) (neg2 b26) (neg2 b85) (neg2 b91) (neg2 b89) (neg2 b75)
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b64 : ¬ v 64 := u5x0 (d2508 v h) (neg2 b27) (neg2 b25) (neg2 b89) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b60 : ¬ v 60 := u5x0 (d2509 v h) (neg2 b27) (neg2 b25) (neg2 b89) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g2.c397 (neg2 b32) (neg2 b34) (neg2 b44) (neg2 b46)

theorem d2511 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b95 : ¬ v 95 := u6x0 (d2502 v h) (neg2 b85) (neg2 b91) (neg2 b89) (neg2 b75) (neg2 b5)
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b94 : ¬ v 94 := u6x0 (d2504 v h) (neg2 b85) (neg2 b91) (neg2 b89) (neg2 b51) (neg2 b75)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : ¬ v 25 := u7x0 (d2510 v h) (neg2 b81) (neg2 b26) (neg2 b85) (neg2 b91) (neg2 b89) (neg2 b75)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  exact u6x6 (d2505 v h) b25 b114 b131 b97 (neg2 b81) (neg2 b50)

theorem d2512 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 137 ∨ ¬ v 54 ∨ ¬ v 51 ∨ ¬ v 14 ∨ ¬ v 50 ∨ v 88 ∨ ¬ v 78 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b139 : v 139 := u10x2 (d1550 v h) b6 b137 (neg2 b2) b88 (neg2 b50) (neg2 b54) (neg2 b14) (neg2 b51) (neg2 b78)
  exact u3x3 h.g6.c876 (neg2 b139) (neg2 b78) b6

theorem d2513 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 14 ∨ ¬ v 54 ∨ ¬ v 51 ∨ ¬ v 50 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  exact u9x9 (d2512 v h) b6 b137 (neg2 b54) (neg2 b51) (neg2 b14) (neg2 b50) b88 (neg2 b78) (neg2 b2)

theorem d2514 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  exact u4x4 h.g1.c152 (neg2 b3) (neg2 b6) (neg2 b31) (neg2 b33)

theorem d2515 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 89 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b85 : ¬ v 85 := u7x0 (d2511 v h) (neg2 b91) (neg2 b89) (neg2 b51) (neg2 b75) (neg2 b5) b4
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b14 : v 14 := u5x1 (d2037 v h) (neg2 b54) (neg2 b51) b85 b4
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b2 : v 2 := u7x6 (d2254 v h) (neg2 b50) (neg2 b78) b134 b117 b100 b4
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b6 : v 6 := u8x0 (d2513 v h) (neg2 b2) (neg2 b78) (neg2 b14) (neg2 b54) (neg2 b51) (neg2 b50) b88
  have b60 : ¬ v 60 := u5x0 (d2514 v h) (neg2 b6) (neg2 b3) (neg2 b89) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b94 : ¬ v 94 := u4x0 (d2162 v h) (neg2 b91) (neg2 b51) (neg2 b59)
  have b26 : v 26 := u5x1 (d2041 v h) (neg2 b87) b94 (neg2 b51) b4
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : ¬ v 81 := u5x3 (d1648 v h) b27 b15 (neg2 b89) (neg2 b54)
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2516 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 19 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b21 : ¬ v 21 := u4x3 h.g1.c197 (neg2 b13) (neg2 b15) (neg2 b19)
  have b64 : ¬ v 64 := u4x0 (d2506 v h) (neg2 b15) (neg2 b89) (neg2 b75)
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  exact u4x4 h.g2.c323 (neg2 b20) (neg2 b23) (neg2 b44) (neg2 b47)

theorem d2517 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  exact u4x4 h.g1.c287 (neg2 b19) (neg2 b21) (neg2 b31) (neg2 b33)

theorem d2518 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g2.c317 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d2519 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 19 ∨ v 91 ∨ ¬ v 89 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b15 : ¬ v 15 := u7x0 (d2516 v h) (neg2 b94) (neg2 b20) (neg2 b85) (neg2 b19) (neg2 b89) (neg2 b75)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b60 : ¬ v 60 := u5x0 (d2517 v h) (neg2 b21) (neg2 b19) (neg2 b89) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b64 : ¬ v 64 := u5x0 (d2518 v h) (neg2 b21) (neg2 b19) (neg2 b89) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g2.c398 (neg2 b32) (neg2 b35) (neg2 b44) (neg2 b47)

theorem d2520 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 94 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 19 ∨ ¬ v 89 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b95 : ¬ v 95 := u5x0 (d2305 v h) (neg2 b15) (neg2 b54) (neg2 b50) (neg2 b5)
  have b64 : ¬ v 64 := u4x0 (d2506 v h) (neg2 b15) (neg2 b89) (neg2 b75)
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b43 : ¬ v 43 := u4x2 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b44)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b114 : ¬ v 114 := u3x0 h.g5.c690 (neg2 b63) b43
  have b97 : ¬ v 97 := u3x0 h.g4.c565 (neg2 b63) b43
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  exact u6x6 (d2505 v h) b25 b114 b131 b97 (neg2 b81) (neg2 b50)

theorem d2521 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 97 ∨ v 131 ∨ v 114 ∨ v 94 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inl z))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b81 : ¬ v 81 := u6x4 (d2505 v h) b25 b114 b131 b97 (neg2 b50)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2522 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 80 ∨ v 91 ∨ ¬ v 89 ∨ v 134 ∨ v 117 ∨ v 100 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b94 : ¬ v 94 := u7x0 (d2519 v h) (neg2 b20) (neg2 b85) (neg2 b19) b91 (neg2 b89) (neg2 b75)
  have b15 : ¬ v 15 := u9x0 (d2520 v h) b94 (neg2 b20) (neg2 b85) (neg2 b19) (neg2 b89) (neg2 b75) (neg2 b5) b4
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b60 : ¬ v 60 := u5x0 (d2517 v h) (neg2 b21) (neg2 b19) (neg2 b89) (neg2 b75)
  have b64 : ¬ v 64 := u5x0 (d2518 v h) (neg2 b21) (neg2 b19) (neg2 b89) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b31 : ¬ v 31 := u4x2 h.g1.c286 (neg2 b19) (neg2 b20) (neg2 b32)
  have b43 : ¬ v 43 := u4x2 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b44)
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b97 : ¬ v 97 := u3x0 h.g4.c565 (neg2 b63) b43
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b95 : v 95 := u4x1 (d2458 v h) b26 (neg2 b85) b4
  exact u2x2 h.g4.c541 (neg2 b95) b58

theorem d2523 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 75 ∨ v 92 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u5x0 (d2490 v h) b92 b86 b4 b88
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b90 : ¬ v 90 := u7x0 (d2498 v h) (neg2 b51) (neg2 b75) (neg2 b5) b92 b4 b86
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b91 : ¬ v 91 := u8x0 (d2515 v h) (neg2 b89) (neg2 b51) (neg2 b75) (neg2 b5) b4 b88 b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b85 : ¬ v 85 := u10x0 (d2522 v h) (neg2 b80) b91 (neg2 b89) b134 b117 b100 (neg2 b75) (neg2 b5) b4
  have b14 : v 14 := u5x1 (d2037 v h) (neg2 b54) (neg2 b51) b85 b4
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  exact u4x4 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19) (neg2 b20)

theorem d2524 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 53 ∨ ¬ v 91 ∨ ¬ v 14 ∨ ¬ v 52 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u5x1 (d2182 v h) b4 (neg2 b57) (neg2 b52) b86
  exact u5x5 (d2364 v h) (neg2 b91) (neg2 b26) (neg2 b57) (neg2 b14) (neg2 b53)

theorem d2525 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 79 ∨ ¬ v 78 ∨ ¬ v 3 ∨ ¬ v 52 ∨ ¬ v 50 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b95 : v 95 := u7x1 (d2224 v h) b94 (neg2 b13) (neg2 b3) (neg2 b52) (neg2 b78) (neg2 b79)
  have b9 : ¬ v 9 := u4x1 h.g0.c11 (neg2 b5) (neg2 b6) (neg2 b10)
  exact u3x3 h.g4.c542 (neg2 b95) (neg2 b50) b9

theorem d2526 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 87 ∨ ¬ v 52 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b91 : v 91 := u7x0 (d2223 v h) (neg2 b13) (neg2 b3) (neg2 b52) (neg2 b78) (neg2 b79) b92
  have b94 : v 94 := u9x0 (d2525 v h) (neg2 b13) (neg2 b6) (neg2 b79) (neg2 b78) (neg2 b3) (neg2 b52) (neg2 b50) (neg2 b5)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b26 : v 26 := u5x1 (d2182 v h) b4 (neg2 b57) (neg2 b52) b86
  have b53 : ¬ v 53 := u7x1 (d2524 v h) (neg2 b57) (neg2 b91) (neg2 b14) (neg2 b52) b4 b86
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u13x13 (d2445 v h) b58 b15 (neg2 b91) (neg2 b13) (neg2 b78) (neg2 b3) (neg2 b52) (neg2 b79) b138 b104 b121 b4 b86

theorem d2527 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 3 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g1.c182 (neg2 b3) (neg2 b6) (neg2 b43) (neg2 b45)

theorem d2528 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 3 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b25 : ¬ v 25 := u4x2 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b27)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  exact u6x6 (d2505 v h) b25 b114 b131 b97 (neg2 b81) (neg2 b50)

theorem d2529 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 96 ∨ ¬ v 6 ∨ ¬ v 78 ∨ ¬ v 52 ∨ ¬ v 50 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b9 : ¬ v 9 := u4x1 h.g0.c11 (neg2 b5) (neg2 b6) (neg2 b10)
  exact u3x3 h.g4.c542 (neg2 b95) (neg2 b50) b9

theorem d2530 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 92 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u5x0 (d2490 v h) b92 b86 b4 b88
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b51 : ¬ v 51 := u6x0 (d2523 v h) (neg2 b75) b92 b4 b88 b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b90 : ¬ v 90 := u8x0 (d2526 v h) (neg2 b87) (neg2 b52) (neg2 b75) (neg2 b5) b92 b4 b86
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b60 : ¬ v 60 := u5x0 (d2514 v h) (neg2 b6) (neg2 b3) (neg2 b89) (neg2 b75)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b64 : ¬ v 64 := u5x0 (d2527 v h) (neg2 b6) (neg2 b89) (neg2 b3) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b81 : ¬ v 81 := u5x0 (d2528 v h) (neg2 b6) (neg2 b89) (neg2 b3) (neg2 b75)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u7x0 (d2529 v h) b96 (neg2 b6) (neg2 b78) (neg2 b52) (neg2 b50) (neg2 b5)
  have b91 : ¬ v 91 := u4x2 (d1825 v h) (neg2 b59) (neg2 b94) (neg2 b63)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : ¬ v 19 := u4x2 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b21)
  exact u3x3 (d2495 v h) b19 (neg2 b80) (neg2 b75)

theorem d2531 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 79 ∨ ¬ v 91 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b54 : ¬ v 54 := u8x7 (d1123 v h) b15 b139 b122 b120 b105 b103 b137
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b74 : ¬ v 74 := u4x3 (d1011 v h) (neg2 b51) (neg2 b53) (neg2 b91)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b49 : ¬ v 49 := u5x4 (d2448 v h) (neg2 b91) (neg2 b53) (neg2 b2) (neg2 b85)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  exact u4x4 (d2493 v h) b19 (neg2 b77) (neg2 b55) (neg2 b50)

theorem d2532 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 91 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 5 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b85 : ¬ v 85 := u7x0 (d2531 v h) (neg2 b79) (neg2 b91) (neg2 b51) b75 (neg2 b5) b4
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b49 : ¬ v 49 := u5x1 (d1553 v h) (neg2 b91) (neg2 b5) (neg2 b51) (neg2 b6)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b2 : v 2 := u7x6 (d2254 v h) (neg2 b50) (neg2 b78) b134 b117 b100 b4
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b19 : v 19 := u4x0 (d2493 v h) (neg2 b77) (neg2 b55) (neg2 b50)
  have b16 : ¬ v 16 := u4x3 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b13)
  have b21 : ¬ v 21 := u4x3 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19)
  have b53 : ¬ v 53 := u3x1 h.g3.c511 (neg2 b91) b16
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b54 : v 54 := u2x1 h.g2.c423 b53
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d2533 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 91 ∨ ¬ v 51 ∨ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b49 : ¬ v 49 := u4x3 (d2471 v h) (neg2 b94) (neg2 b91) (neg2 b51)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b3 : v 3 := u8x0 (d1786 v h) (neg2 b76) b115 b98 b1 b86 b132 (neg2 b77)
  have b19 : v 19 := u4x0 (d2493 v h) (neg2 b77) (neg2 b55) (neg2 b50)
  exact u4x4 h.g0.c124 (neg2 b3) (neg2 b10) (neg2 b19) (neg2 b23)

theorem d2534 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 50 ∨ ¬ v 55 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : ¬ v 74 := u3x0 h.g2.c436 (neg2 b55) b19
  have b77 : ¬ v 77 := u4x1 (d2493 v h) b19 (neg2 b55) (neg2 b50)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  exact u2x2 h.g3.c449 (neg2 b76) b77

theorem d2535 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 19 ∨ ¬ v 85 ∨ v 94 ∨ ¬ v 91 ∨ v 75 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b49 : ¬ v 49 := u7x5 (d2454 v h) (neg2 b81) (neg2 b19) (neg2 b91) (neg2 b2) (neg2 b85) b4
  have b76 : ¬ v 76 := u3x0 h.g3.c453 (neg2 b81) b25
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d2536 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 85 ∨ v 94 ∨ ¬ v 89 ∨ ¬ v 91 ∨ v 75 ∨ ¬ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b95 : v 95 := u7x0 (d2535 v h) (neg2 b19) (neg2 b85) b94 (neg2 b91) b75 b4
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b41 : ¬ v 41 := u6x0 (d1144 v h) (neg2 b2) (neg2 b5) (neg2 b85) (neg2 b89) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d2307 v h) (neg2 b9) (neg2 b95) (neg2 b89) (neg2 b5)
  have b62 : ¬ v 62 := u3x1 h.g4.c547 (neg2 b95) b41
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g2.c382 (neg2 b32) (neg2 b34) (neg2 b38) (neg2 b40)

theorem d2537 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 89 ∨ ¬ v 91 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b57 : ¬ v 57 := u5x1 (d2052 v h) (neg2 b91) (neg2 b26) (neg2 b49) (neg2 b2)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  exact u2x2 h.g2.c425 b57 b58

theorem d2538 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 94 ∨ ¬ v 89 ∨ ¬ v 91 ∨ v 75 ∨ ¬ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b50 : ¬ v 50 := u8x0 (d2536 v h) (neg2 b85) b94 (neg2 b89) (neg2 b91) b75 (neg2 b5) b4
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b63 : ¬ v 63 := u4x2 (d1670 v h) (neg2 b91) (neg2 b85) (neg2 b49)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b26 : ¬ v 26 := u6x0 (d2537 v h) (neg2 b49) (neg2 b2) (neg2 b89) (neg2 b91) (neg2 b5)
  have b95 : v 95 := u4x1 (d2458 v h) b26 (neg2 b85) b4
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  have b60 : ¬ v 60 := u5x0 (d2460 v h) (neg2 b47) (neg2 b95) (neg2 b45) (neg2 b89)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b7) (neg2 b32) (neg2 b34)

theorem d2539 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 14 ∨ v 94 ∨ ¬ v 89 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b81 : ¬ v 81 := u5x3 (d1648 v h) b27 b15 (neg2 b89) (neg2 b54)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2540 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 51 ∨ v 92 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u5x0 (d2530 v h) b92 b4 b88 b86
  have b5 : v 5 := u5x0 (d2490 v h) b92 b86 b4 b88
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b90 : ¬ v 90 := u7x0 (d2532 v h) (neg2 b91) (neg2 b51) b75 (neg2 b5) b4 b86
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b94 : ¬ v 94 := u5x0 (d2533 v h) (neg2 b91) (neg2 b51) b75 b86
  have b85 : ¬ v 85 := u7x0 (d2538 v h) b94 (neg2 b89) (neg2 b91) b75 (neg2 b5) b4
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b14 : v 14 := u5x1 (d2037 v h) (neg2 b54) (neg2 b51) b85 b4
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b26 : v 26 := u5x1 (d2041 v h) (neg2 b87) b94 (neg2 b51) b4
  have b2 : ¬ v 2 := u6x0 (d2539 v h) (neg2 b26) (neg2 b14) b94 (neg2 b89) (neg2 b5)
  have b74 : v 74 := u5x1 (d2372 v h) b75 b4 b86 b2
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b59 : ¬ v 59 := u4x1 (d1006 v h) (neg2 b51) (neg2 b91) (neg2 b74)
  have b57 : ¬ v 57 := u5x0 (d2473 v h) (neg2 b3) (neg2 b74) (neg2 b8) (neg2 b91)
  have b6 : ¬ v 6 := u5x4 (d1553 v h) (neg2 b91) (neg2 b49) (neg2 b5) (neg2 b51)
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b139 : ¬ v 139 := u3x0 h.g6.c876 (neg2 b78) b6
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b15 : v 15 := u8x0 (d1123 v h) b139 b122 b120 b105 b103 b137 (neg2 b54)
  exact u4x4 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26) (neg2 b27)

theorem d2541 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 55 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b49 : ¬ v 49 := u5x3 (d2117 v h) (neg2 b94) (neg2 b55) (neg2 b85) (neg2 b2)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b3 : ¬ v 3 := u4x0 h.g0.c124 (neg2 b10) (neg2 b19) (neg2 b23)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  exact u8x8 (d1786 v h) b3 (neg2 b76) b115 b98 b1 b86 b132 (neg2 b77)

theorem d2542 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 74 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b49 : ¬ v 49 := u4x3 (d2487 v h) b25 (neg2 b81) (neg2 b74)
  exact u2x2 h.g2.c433 (neg2 b74) b49

theorem d2543 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 94 ∨ ¬ v 55 ∨ ¬ v 54 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 80 ∨ v 75 ∨ ¬ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b15 : v 15 := u8x0 (d1123 v h) b139 b122 b120 b105 b103 b137 (neg2 b54)
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b95 : ¬ v 95 := u5x0 (d2305 v h) (neg2 b15) (neg2 b54) (neg2 b50) (neg2 b5)
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b76 : ¬ v 76 := u7x2 (d2463 v h) b95 b94 (neg2 b20) (neg2 b80) (neg2 b85) b4
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  exact u3x3 (d2542 v h) (neg2 b81) (neg2 b74) b25

theorem d2544 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 51 ∨ v 92 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b91 : ¬ v 91 := u6x0 (d2540 v h) (neg2 b51) b92 b4 b88 b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b75 : ¬ v 75 := u5x0 (d2530 v h) b92 b4 b88 b86
  have b5 : v 5 := u5x0 (d2490 v h) b92 b86 b4 b88
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b90 : ¬ v 90 := u3x0 h.g3.c502 (neg2 b80) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b15 : v 15 := u8x0 (d1123 v h) b139 b122 b120 b105 b103 b137 (neg2 b54)
  have b94 : ¬ v 94 := u7x0 (d2541 v h) (neg2 b55) (neg2 b2) (neg2 b85) (neg2 b51) b75 b86
  have b50 : ¬ v 50 := u10x0 (d2543 v h) b94 (neg2 b55) (neg2 b54) (neg2 b20) (neg2 b85) (neg2 b80) b75 (neg2 b5) b4
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b74 : ¬ v 74 := u7x0 (d2461 v h) (neg2 b89) (neg2 b20) (neg2 b80) (neg2 b85) (neg2 b49) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b95 : v 95 := u7x0 (d2463 v h) b94 (neg2 b76) (neg2 b20) (neg2 b80) (neg2 b85) b4
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b27)
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  exact u6x6 (d1154 v h) b1 (neg2 b49) b98 b115 b132 (neg2 b77)

theorem d2545 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 20 ∨ ¬ v 87 ∨ ¬ v 93 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 5 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b8 : v 8 := u3x2 h.g3.c526 (neg2 b93) (neg2 b78)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b20) (neg2 b21)
  have b74 : v 74 := u5x1 (d2372 v h) b75 b4 b86 b2
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b13 : ¬ v 13 := u4x2 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b16)
  exact u4x4 (d2479 v h) b13 b76 (neg2 b79) b75

theorem d2546 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 14 ∨ ¬ v 89 ∨ ¬ v 20 ∨ v 91 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u6x6 (d1869 v h) b21 b121 b91 b104 (neg2 b89) b138

theorem d2548 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 92 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b75 : ¬ v 75 := u5x0 (d2530 v h) b92 b4 b88 b86
  have b5 : v 5 := u5x0 (d2490 v h) b92 b86 b4 b88
  have b91 : ¬ v 91 := u6x0 (d2540 v h) (neg2 b51) b92 b4 b88 b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b85 : ¬ v 85 := u6x0 (d2544 v h) (neg2 b51) b92 b4 b88 b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b90 : ¬ v 90 := u9x0 (d2545 v h) (neg2 b20) (neg2 b87) (neg2 b93) (neg2 b51) b75 (neg2 b5) b4 b86
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b14 : v 14 := u5x1 (d2037 v h) (neg2 b54) (neg2 b51) b85 b4
  have b2 : ¬ v 2 := u6x0 (d2546 v h) (neg2 b14) (neg2 b89) (neg2 b20) b91 (neg2 b5)
  have b74 : v 74 := u5x1 (d2372 v h) b75 b4 b86 b2
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b15 : ¬ v 15 := u9x0 (d2476 v h) (neg2 b74) (neg2 b89) (neg2 b19) (neg2 b20) (neg2 b14) (neg2 b87) (neg2 b51) b4
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b6 : ¬ v 6 := u4x1 h.g0.c122 (neg2 b3) (neg2 b19) (neg2 b21)
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  exact u8x8 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b6 b137

theorem d2549 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 54 ∨ ¬ v 79 ∨ ¬ v 20 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b76 : ¬ v 76 := u5x1 (d1797 v h) (neg2 b79) (neg2 b87) (neg2 b19) (neg2 b20)
  exact u4x4 (d2469 v h) b13 b76 (neg2 b79) (neg2 b54)

theorem d2551 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 79 ∨ ¬ v 20 ∨ ¬ v 91 ∨ v 75 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b74 : ¬ v 74 := u3x0 h.g2.c436 (neg2 b55) b19
  have b50 : ¬ v 50 := u4x1 (d2534 v h) b19 (neg2 b55) b75
  have b2 : v 2 := u5x4 (d2372 v h) b75 b74 b4 b86
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b7 : ¬ v 7 := u4x1 h.g0.c22 (neg2 b2) (neg2 b14) (neg2 b16)
  exact u3x3 h.g3.c509 (neg2 b91) (neg2 b49) b7

theorem d2552 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 20 ∨ ¬ v 91 ∨ ¬ v 87 ∨ v 75 ∨ ¬ v 5 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b53 : ¬ v 53 := u8x0 (d2551 v h) (neg2 b14) (neg2 b79) (neg2 b20) (neg2 b91) b75 b4 b86
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b19 : ¬ v 19 := u5x0 (d2549 v h) (neg2 b54) (neg2 b79) (neg2 b20) (neg2 b87)
  have b74 : ¬ v 74 := u3x0 h.g2.c436 (neg2 b55) b19
  have b2 : v 2 := u5x4 (d2372 v h) b75 b74 b4 b86
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d2553 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 50 ∨ ¬ v 20 ∨ ¬ v 55 ∨ ¬ v 52 ∨ v 75 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b26 : v 26 := u5x1 (d2182 v h) b4 (neg2 b57) (neg2 b52) b86
  have b74 : ¬ v 74 := u7x3 (d2489 v h) (neg2 b57) (neg2 b19) (neg2 b20) (neg2 b52) b4 b86
  have b97 : ¬ v 97 := u10x0 (d1802 v h) (neg2 b23) (neg2 b94) b101 b135 b118 b86 b4 (neg2 b19) (neg2 b20)
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  exact u8x8 (d1136 v h) b1 b131 b114 b97 b98 b115 b132 (neg2 b77)

theorem d2554 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 6 ∨ ¬ v 55 ∨ ¬ v 87 ∨ ¬ v 52 ∨ v 75 ∨ ¬ v 5 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b20 : v 20 := u7x0 (d2478 v h) (neg2 b55) (neg2 b78) b101 b135 b118 b4
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b94 : ¬ v 94 := u8x0 (d2553 v h) (neg2 b50) (neg2 b20) (neg2 b55) (neg2 b52) b75 b4 b86
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b96 : v 96 := u7x1 (d2529 v h) b94 (neg2 b6) (neg2 b78) (neg2 b52) (neg2 b50) (neg2 b5)
  have b9 : ¬ v 9 := u4x1 h.g0.c11 (neg2 b5) (neg2 b6) (neg2 b10)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b77 : ¬ v 77 := u3x1 h.g4.c550 (neg2 b96) b9
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  exact u3x3 (d2542 v h) (neg2 b81) (neg2 b74) b25

theorem d2555 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 92 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b51 : ¬ v 51 := u5x0 (d2548 v h) b92 b4 b88 b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b75 : ¬ v 75 := u5x0 (d2530 v h) b92 b4 b88 b86
  have b5 : v 5 := u5x0 (d2490 v h) b92 b86 b4 b88
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b20 : v 20 := u7x0 (d2478 v h) (neg2 b55) (neg2 b78) b101 b135 b118 b4
  have b79 : ¬ v 79 := u8x0 (d2552 v h) (neg2 b20) (neg2 b91) (neg2 b87) b75 (neg2 b5) b4 b86
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b50 : ¬ v 50 := u9x0 (d2554 v h) (neg2 b6) (neg2 b55) (neg2 b87) (neg2 b52) b75 (neg2 b5) b4 b86
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b3 : v 3 := u5x0 (d1636 v h) b1 (neg2 b78) (neg2 b49) (neg2 b52)
  have b74 : ¬ v 74 := u8x1 (d2488 v h) (neg2 b91) (neg2 b89) (neg2 b6) (neg2 b87) (neg2 b52) (neg2 b49) b4
  have b2 : v 2 := u5x4 (d2372 v h) b75 b74 b4 b86
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b26 : ¬ v 26 := u6x0 (d2537 v h) (neg2 b49) (neg2 b2) (neg2 b89) (neg2 b91) (neg2 b5)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b94 : ¬ v 94 := u9x0 (d2058 v h) (neg2 b91) (neg2 b89) b26 (neg2 b49) b101 b135 b118 b4
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b17 : ¬ v 17 := u4x3 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b13)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  exact u3x3 h.g4.c544 (neg2 b95) (neg2 b54) b17

theorem d2556 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 78 ∨ ¬ v 52 ∨ v 75 ∨ ¬ v 5 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b20) (neg2 b21)
  have b74 : v 74 := u5x1 (d2372 v h) b75 b4 b86 b2
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b134 : v 134 := u9x3 (d1632 v h) (neg2 b20) b136 (neg2 b21) (neg2 b6) (neg2 b5) (neg2 b78) (neg2 b49) (neg2 b52)
  exact u3x3 h.g6.c834 (neg2 b134) (neg2 b49) b2

theorem d2557 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 4 ∨ v 86 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b5 : v 5 := u5x0 (d2490 v h) b92 b86 b4 b88
  have b75 : ¬ v 75 := u5x0 (d2530 v h) b92 b4 b88 b86
  have b51 : ¬ v 51 := u5x0 (d2548 v h) b92 b4 b88 b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b91 : ¬ v 91 := u5x0 (d2555 v h) b92 b4 b88 b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b8 : v 8 := u4x0 (d1624 v h) (neg2 b78) (neg2 b52) b91
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b90 : ¬ v 90 := u9x0 (d2556 v h) (neg2 b20) (neg2 b80) (neg2 b78) (neg2 b52) b75 (neg2 b5) b4 b86
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b7 : ¬ v 7 := u4x1 h.g0.c10 (neg2 b5) (neg2 b6) (neg2 b8)
  have b77 : ¬ v 77 := u3x1 h.g3.c525 (neg2 b93) b7
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b3 : v 3 := u5x0 (d1636 v h) b1 (neg2 b78) (neg2 b49) (neg2 b52)
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b56 : ¬ v 56 := u5x2 (d1814 v h) (neg2 b89) (neg2 b19) (neg2 b3) (neg2 b52)
  have b21 : ¬ v 21 := u4x3 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19)
  have b57 : ¬ v 57 := u7x0 (d2489 v h) (neg2 b19) (neg2 b20) (neg2 b74) (neg2 b52) b4 b86
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b15 : v 15 := u8x0 (d1123 v h) b139 b122 b120 b105 b103 b137 (neg2 b54)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b17 : ¬ v 17 := u4x3 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b15)
  have b23 : ¬ v 23 := u4x3 h.g0.c124 (neg2 b3) (neg2 b10) (neg2 b19)
  have b95 : ¬ v 95 := u3x0 h.g4.c544 (neg2 b54) b17
  have b96 : ¬ v 96 := u3x0 h.g4.c553 (neg2 b80) b23
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2559 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 20 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 75 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  exact u4x4 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19) (neg2 b20)

theorem d2562 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 85 ∨ v 135 ∨ v 118 ∨ v 101 ∨ ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 75 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b39 : ¬ v 39 := u6x0 (d2206 v h) (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b85) (neg2 b75)
  have b45 : ¬ v 45 := u6x0 (d2435 v h) (neg2 b15) (neg2 b13) (neg2 b85) (neg2 b14) (neg2 b75)
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b84 : ¬ v 84 := u3x1 h.g3.c506 (neg2 b90) b45
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b102 : v 102 := u8x3 (d1134 v h) b4 b119 b136 b118 b101 b135 (neg2 b51)
  have b82 : v 82 := u2x1 h.g4.c599 (neg2 b102)
  have b33 : v 33 := u3x2 h.g3.c504 (neg2 b90) (neg2 b82)
  have b32 : ¬ v 32 := u4x2 h.g1.c231 (neg2 b14) (neg2 b15) (neg2 b33)
  have b31 : ¬ v 31 := u4x2 h.g1.c227 (neg2 b13) (neg2 b15) (neg2 b33)
  have b59 : ¬ v 59 := u3x1 h.g3.c463 (neg2 b85) b32
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  exact u2x2 h.g2.c426 b59 b60

theorem d2563 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 16 ∨ ¬ v 13 ∨ ¬ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  exact u4x4 h.g1.c228 (neg2 b13) (neg2 b16) (neg2 b31) (neg2 b34)

theorem d2564 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 16 ∨ ¬ v 13 ∨ ¬ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u4x4 h.g1.c258 (neg2 b13) (neg2 b16) (neg2 b43) (neg2 b46)

theorem d2565 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 63 ∨ ¬ v 59 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 15 ∨ v 135 ∨ v 118 ∨ v 101 ∨ ¬ v 79 ∨ ¬ v 51 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b33 : ¬ v 33 := u4x2 h.g1.c161 (neg2 b6) (neg2 b10) (neg2 b35)
  have b137 : ¬ v 137 := u3x0 h.g6.c864 (neg2 b59) b33
  have b120 : ¬ v 120 := u3x0 h.g5.c739 (neg2 b59) b33
  have b103 : v 103 := u8x5 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b15 b137
  have b27 : v 27 := u3x2 h.g5.c613 (neg2 b103) (neg2 b57)
  have b45 : ¬ v 45 := u10x4 (d2420 v h) b4 (neg2 b51) (neg2 b27) (neg2 b57) (neg2 b63) b101 b135 b118 b86
  exact u3x3 h.g5.c615 (neg2 b103) (neg2 b63) b45

theorem d2566 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b20 : ¬ v 20 := u6x1 (d2559 v h) (neg2 b79) (neg2 b51) (neg2 b19) (neg2 b75) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b78 : ¬ v 78 := u5x2 (d2257 v h) b20 (neg2 b51) b4 (neg2 b56)
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b15 : ¬ v 15 := u9x0 (d2562 v h) (neg2 b85) b135 b118 b101 (neg2 b90) (neg2 b51) (neg2 b75) b4
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b53 : ¬ v 53 := u6x1 (d1260 v h) b15 (neg2 b79) b121 b138 b104
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b60 : ¬ v 60 := u5x0 (d2563 v h) (neg2 b16) (neg2 b13) (neg2 b75) (neg2 b92)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b31 : ¬ v 31 := u4x2 h.g1.c226 (neg2 b13) (neg2 b14) (neg2 b32)
  have b64 : ¬ v 64 := u5x0 (d2564 v h) (neg2 b16) (neg2 b13) (neg2 b75) (neg2 b92)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b94 : ¬ v 94 := u14x0 (d2565 v h) (neg2 b63) (neg2 b59) b138 b104 b121 b15 b135 b118 b101 (neg2 b79) (neg2 b51) b4 b86
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b43 : ¬ v 43 := u4x2 h.g1.c256 (neg2 b13) (neg2 b14) (neg2 b44)
  have b97 : ¬ v 97 := u3x0 h.g4.c565 (neg2 b63) b43
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b28 : ¬ v 28 := u4x3 h.g1.c213 (neg2 b13) (neg2 b16) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25)
  have b58 : ¬ v 58 := u3x1 h.g3.c520 (neg2 b92) b28
  have b95 : v 95 := u4x1 (d2458 v h) b26 (neg2 b85) b4
  exact u2x2 h.g4.c541 (neg2 b95) b58

theorem d2567 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 60 ∨ ¬ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u4x4 h.g2.c393 (neg2 b31) (neg2 b34) (neg2 b43) (neg2 b46)

theorem d2568 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 94 ∨ ¬ v 53 ∨ ¬ v 85 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  exact u5x5 (d2248 v h) (neg2 b94) (neg2 b53) (neg2 b14) (neg2 b44) (neg2 b63)

theorem d2569 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 53 ∨ ¬ v 85 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b63 : ¬ v 63 := u5x0 (d2568 v h) (neg2 b94) (neg2 b53) (neg2 b85) (neg2 b14)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b60 : ¬ v 60 := u4x1 (d2567 v h) (neg2 b64) (neg2 b75) (neg2 b92)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g1.c233 (neg2 b14) (neg2 b17) (neg2 b32) (neg2 b35)

theorem d2570 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 102 ∨ ¬ v 44 ∨ ¬ v 5 ∨ ¬ v 85 ∨ v 135 ∨ v 118 ∨ v 101 ∨ ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 7 ∨ ¬ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b45 : ¬ v 45 := u4x3 h.g0.c96 (neg2 b2) (neg2 b5) (neg2 b44)
  have b84 : ¬ v 84 := u3x1 h.g3.c506 (neg2 b90) b45
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b119 : v 119 := u8x1 (d1134 v h) b4 b136 b102 b118 b101 b135 (neg2 b51)
  have b83 : v 83 := u2x1 h.g5.c724 (neg2 b119)
  have b39 : v 39 := u3x2 h.g3.c505 (neg2 b90) (neg2 b83)
  have b38 : ¬ v 38 := u4x2 h.g0.c81 (neg2 b2) (neg2 b5) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g0.c85 (neg2 b5) (neg2 b7) (neg2 b39)
  have b61 : ¬ v 61 := u3x1 h.g3.c464 (neg2 b85) b38
  have b62 : ¬ v 62 := u3x1 h.g3.c522 (neg2 b92) b40
  exact u2x2 h.g2.c427 b61 b62

theorem d2571 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 114 ∨ v 97 ∨ v 94 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b131 : v 131 := u6x2 (d2521 v h) b25 b97 b114 b94 (neg2 b75)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  exact u3x3 h.g6.c813 (neg2 b131) (neg2 b57) b25

theorem d2572 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 94 ∨ ¬ v 85 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b64 : ¬ v 64 := u4x0 (d2567 v h) (neg2 b60) (neg2 b75) (neg2 b92)
  have b32 : ¬ v 32 := u4x3 h.g1.c226 (neg2 b13) (neg2 b14) (neg2 b31)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b59 : ¬ v 59 := u3x1 h.g3.c463 (neg2 b85) b32
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b43 : ¬ v 43 := u4x2 h.g1.c256 (neg2 b13) (neg2 b14) (neg2 b44)
  have b114 : ¬ v 114 := u3x0 h.g5.c690 (neg2 b63) b43
  have b25 : v 25 := u5x0 (d2571 v h) b114 b97 b94 (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25)
  have b28 : ¬ v 28 := u4x1 h.g2.c333 (neg2 b25) (neg2 b31) (neg2 b34)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : ¬ v 58 := u3x1 h.g3.c520 (neg2 b92) b28
  exact u2x2 h.g2.c425 b57 b58

theorem d2573 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 131 ∨ v 114 ∨ v 94 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b97 : v 97 := u6x1 (d2521 v h) b25 b131 b114 b94 (neg2 b75)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  exact u3x3 h.g4.c563 (neg2 b97) (neg2 b57) b25

theorem d2574 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 5 ∨ v 105 ∨ v 139 ∨ v 122 ∨ v 15 ∨ ¬ v 85 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b94 : ¬ v 94 := u6x0 (d2569 v h) (neg2 b53) (neg2 b85) (neg2 b14) (neg2 b75) (neg2 b92)
  have b60 : ¬ v 60 := u7x0 (d2572 v h) b94 (neg2 b85) (neg2 b13) (neg2 b14) (neg2 b75) (neg2 b92)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b31 : ¬ v 31 := u4x2 h.g1.c226 (neg2 b13) (neg2 b14) (neg2 b32)
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b95 : v 95 := u4x1 (d2458 v h) b26 (neg2 b85) b4
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b121 : ¬ v 121 := u5x0 (d1704 v h) (neg2 b25) (neg2 b19) (neg2 b58) (neg2 b56)
  have b21 : ¬ v 21 := u4x2 h.g0.c41 (neg2 b5) (neg2 b9) (neg2 b23)
  have b138 : v 138 := u8x7 (d1277 v h) b15 (neg2 b53) b122 b105 b121 b104 b139
  exact u3x3 h.g6.c870 (neg2 b138) (neg2 b56) b21

theorem d2575 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b20 : ¬ v 20 := u6x1 (d2559 v h) (neg2 b79) (neg2 b51) (neg2 b19) (neg2 b75) b4
  have b78 : ¬ v 78 := u5x2 (d2257 v h) b20 (neg2 b51) b4 (neg2 b56)
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b15 : ¬ v 15 := u9x0 (d2562 v h) (neg2 b85) b135 b118 b101 (neg2 b90) (neg2 b51) (neg2 b75) b4
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b5 : v 5 := u7x0 (d2566 v h) (neg2 b90) (neg2 b51) (neg2 b75) (neg2 b92) b4 b86
  have b53 : ¬ v 53 := u12x0 (d2574 v h) (neg2 b5) b105 b139 b122 b15 (neg2 b85) (neg2 b13) (neg2 b14) (neg2 b75) (neg2 b92) b4
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b60 : ¬ v 60 := u5x0 (d2563 v h) (neg2 b16) (neg2 b13) (neg2 b75) (neg2 b92)
  have b64 : ¬ v 64 := u5x0 (d2564 v h) (neg2 b16) (neg2 b13) (neg2 b75) (neg2 b92)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b94 : ¬ v 94 := u14x0 (d2565 v h) (neg2 b63) (neg2 b59) b138 b104 b121 b15 b135 b118 b101 (neg2 b79) (neg2 b51) b4 b86
  have b31 : ¬ v 31 := u4x2 h.g1.c226 (neg2 b13) (neg2 b14) (neg2 b32)
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g1.c213 (neg2 b13) (neg2 b16) (neg2 b25)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : ¬ v 58 := u3x1 h.g3.c520 (neg2 b92) b28
  exact u2x2 h.g2.c425 b57 b58

theorem d2577 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 63 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g2.c398 (neg2 b32) (neg2 b35) (neg2 b44) (neg2 b47)

theorem d2578 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 95 ∨ ¬ v 57 ∨ ¬ v 21 ∨ ¬ v 89 ∨ ¬ v 19 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b25 : ¬ v 25 := u4x2 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b27)
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  exact u5x5 (d2571 v h) b25 b114 b97 b94 (neg2 b75)

theorem d2579 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 75 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : v 92 := u4x0 (d2557 v h) b4 b86 b88
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b90 : ¬ v 90 := u6x0 (d2575 v h) (neg2 b51) (neg2 b75) (neg2 b92) b4 b86
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b5 : v 5 := u3x2 h.g3.c492 (neg2 b89) (neg2 b50)
  have b58 : ¬ v 58 := u5x0 (d1909 v h) (neg2 b92) (neg2 b89) (neg2 b7) (neg2 b5)
  have b60 : ¬ v 60 := u5x0 (d2316 v h) (neg2 b89) (neg2 b7) (neg2 b92) (neg2 b5)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b64 : ¬ v 64 := u5x0 (d2518 v h) (neg2 b21) (neg2 b19) (neg2 b89) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b94 : v 94 := u7x0 (d2578 v h) b95 (neg2 b57) (neg2 b21) (neg2 b89) (neg2 b19) (neg2 b75)
  have b85 : ¬ v 85 := u4x1 (d2577 v h) (neg2 b94) (neg2 b63) (neg2 b59)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b14 : v 14 := u5x1 (d2037 v h) (neg2 b54) (neg2 b51) b85 b4
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b20 : ¬ v 20 := u4x3 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19)
  exact u5x5 (d2257 v h) b20 (neg2 b51) (neg2 b78) b4 (neg2 b56)

theorem d2580 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : v 92 := u4x0 (d2557 v h) b4 b86 b88
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b51 : ¬ v 51 := u5x0 (d2579 v h) (neg2 b75) b4 b88 b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b62 : ¬ v 62 := u4x1 (d1524 v h) (neg2 b52) (neg2 b92) (neg2 b75)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b121 : ¬ v 121 := u2x0 h.g5.c741 b62
  have b104 : ¬ v 104 := u5x0 (d1813 v h) (neg2 b19) (neg2 b56) (neg2 b3) (neg2 b52)
  have b89 : ¬ v 89 := u5x0 (d1814 v h) (neg2 b19) (neg2 b56) (neg2 b3) (neg2 b52)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : ¬ v 5 := u4x0 h.g0.c10 (neg2 b7) (neg2 b6) (neg2 b8)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b16 : ¬ v 16 := u4x3 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b13)
  have b53 : ¬ v 53 := u8x0 (d2444 v h) (neg2 b6) (neg2 b3) (neg2 b79) b138 b104 b121 (neg2 b50)
  have b54 : ¬ v 54 := u3x1 h.g3.c519 (neg2 b92) b16
  exact u2x2 h.g2.c423 b53 b54

theorem d2581 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 3 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  exact u4x4 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b13) (neg2 b17)

theorem d2582 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 94 ∨ ¬ v 74 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 85 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  exact u3x3 (d2542 v h) (neg2 b81) (neg2 b74) b25

theorem d2583 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b94 : ¬ v 94 := u5x0 (d2581 v h) (neg2 b3) (neg2 b13) (neg2 b53) (neg2 b51)
  have b95 : v 95 := u7x0 (d2582 v h) b94 (neg2 b74) (neg2 b13) (neg2 b14) (neg2 b85) b4
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g1.c241 (neg2 b13) (neg2 b14) (neg2 b37) (neg2 b38)

theorem d2584 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 77 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b63 : ¬ v 63 := u5x0 (d2568 v h) (neg2 b94) (neg2 b53) (neg2 b85) (neg2 b14)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b3 : ¬ v 3 := u5x1 (d2581 v h) (neg2 b94) (neg2 b13) (neg2 b53) (neg2 b51)
  have b131 : ¬ v 131 := u2x0 h.g6.c808 b63
  have b9 : ¬ v 9 := u4x1 h.g0.c23 (neg2 b2) (neg2 b14) (neg2 b17)
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b49 : ¬ v 49 := u3x1 h.g4.c534 (neg2 b94) b9
  have b50 : ¬ v 50 := u6x3 (d1221 v h) b1 b114 b97 b131 (neg2 b77)
  exact u2x2 h.g2.c421 b49 b50

theorem d2585 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 53 ∨ ¬ v 90 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b32 : ¬ v 32 := u5x3 (d1389 v h) (neg2 b92) (neg2 b2) (neg2 b50) (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b34)
  have b135 : ¬ v 135 := u3x0 h.g6.c847 (neg2 b60) b32
  have b118 : ¬ v 118 := u3x0 h.g5.c722 (neg2 b60) b32
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b104 : v 104 := u6x5 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138
  have b21 : v 21 := u3x2 h.g5.c620 (neg2 b104) (neg2 b56)
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b44 : ¬ v 44 := u13x2 (d2570 v h) (neg2 b2) b102 (neg2 b5) (neg2 b85) b135 b118 b101 (neg2 b90) (neg2 b51) (neg2 b7) (neg2 b92) b4
  have b63 : ¬ v 63 := u3x1 h.g3.c465 (neg2 b85) b44
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b45 : v 45 := u3x2 h.g5.c623 (neg2 b104) (neg2 b64)
  exact u4x4 h.g0.c100 (neg2 b5) (neg2 b7) (neg2 b45) (neg2 b46)

theorem d2586 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : ¬ v 38 := u4x2 h.g0.c81 (neg2 b2) (neg2 b5) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g0.c85 (neg2 b5) (neg2 b7) (neg2 b39)
  have b61 : ¬ v 61 := u3x1 h.g3.c464 (neg2 b85) b38
  have b62 : ¬ v 62 := u3x1 h.g3.c522 (neg2 b92) b40
  exact u2x2 h.g2.c427 b61 b62

theorem d2587 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 119 ∨ v 102 ∨ v 104 ∨ v 101 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 53 ∨ ¬ v 90 ∨ ¬ v 2 ∨ ¬ v 51 ∨ ¬ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b44 : ¬ v 44 := u4x2 h.g0.c97 (neg2 b2) (neg2 b7) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g0.c100 (neg2 b5) (neg2 b7) (neg2 b46)
  have b118 : ¬ v 118 := u3x0 h.g5.c723 (neg2 b64) b44
  have b84 : ¬ v 84 := u3x1 h.g3.c506 (neg2 b90) b45
  have b121 : ¬ v 121 := u3x0 h.g6.c748 (neg2 b64) b45
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b138 : v 138 := u6x4 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b104
  have b135 : v 135 := u8x6 (d1134 v h) b4 b119 b136 b102 b118 b101 (neg2 b51)
  have b21 : v 21 := u3x2 h.g6.c870 (neg2 b138) (neg2 b56)
  have b20 : v 20 := u3x2 h.g6.c845 (neg2 b135) (neg2 b56)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20) (neg2 b21)

theorem d2588 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 76 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 90 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b60 : ¬ v 60 := u10x0 (d2585 v h) (neg2 b50) (neg2 b5) (neg2 b53) (neg2 b90) (neg2 b2) (neg2 b85) (neg2 b51) (neg2 b92) b4
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b101 : ¬ v 101 := u2x0 h.g4.c591 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b31 : ¬ v 31 := u4x2 h.g1.c226 (neg2 b13) (neg2 b14) (neg2 b32)
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b97 : v 97 := u6x2 (d1221 v h) b1 b114 (neg2 b50) b131 (neg2 b77)
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b39 : ¬ v 39 := u6x0 (d2586 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b85) (neg2 b92)
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b64 : ¬ v 64 := u13x0 (d2587 v h) b119 b102 b104 b101 (neg2 b7) (neg2 b5) (neg2 b53) (neg2 b90) (neg2 b2) (neg2 b51) (neg2 b92) b4
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b43 : v 43 := u3x2 h.g4.c565 (neg2 b97) (neg2 b63)
  exact u4x4 h.g1.c256 (neg2 b13) (neg2 b14) (neg2 b43) (neg2 b44)

theorem d2589 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 94 ∨ ¬ v 5 ∨ ¬ v 90 ∨ ¬ v 2 ∨ ¬ v 85 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  exact u3x3 h.g3.c503 (neg2 b90) (neg2 b81) b27

theorem d2590 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 90 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b74 : ¬ v 74 := u8x0 (d2583 v h) (neg2 b13) (neg2 b53) (neg2 b14) (neg2 b85) (neg2 b51) (neg2 b92) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b99 : ¬ v 99 := u3x0 h.g4.c575 (neg2 b77) b1
  have b116 : ¬ v 116 := u3x0 h.g5.c700 (neg2 b77) b1
  have b133 : ¬ v 133 := u3x0 h.g6.c825 (neg2 b77) b1
  have b94 : ¬ v 94 := u8x0 (d2584 v h) (neg2 b77) (neg2 b13) (neg2 b53) (neg2 b14) (neg2 b2) (neg2 b85) (neg2 b51)
  have b50 : ¬ v 50 := u10x0 (d2588 v h) (neg2 b76) (neg2 b13) (neg2 b53) (neg2 b90) (neg2 b2) (neg2 b85) (neg2 b51) (neg2 b92) b4
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b19 : v 19 := u8x0 (d2012 v h) b133 b99 b116 (neg2 b56) b97 b114 b131
  have b20 : ¬ v 20 := u4x3 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19)
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b95 : v 95 := u7x0 (d2589 v h) b94 (neg2 b5) (neg2 b90) (neg2 b2) (neg2 b85) b4
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b82 : ¬ v 82 := u8x0 (d1703 v h) (neg2 b85) (neg2 b19) (neg2 b2) (neg2 b76) (neg2 b90) (neg2 b23) (neg2 b95)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b39 : ¬ v 39 := u4x3 h.g0.c81 (neg2 b2) (neg2 b5) (neg2 b38)
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b136 : v 136 := u8x2 (d1134 v h) b4 b119 b102 b118 b101 b135 (neg2 b51)
  have b63 : ¬ v 63 := u16x11 (d1702 v h) b4 b119 b101 b118 (neg2 b19) (neg2 b2) (neg2 b76) (neg2 b13) (neg2 b14) (neg2 b90) b135 (neg2 b51) b86 (neg2 b23) (neg2 b95)
  have b84 : v 84 := u2x1 h.g6.c849 (neg2 b136)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b43 : v 43 := u3x2 h.g3.c456 (neg2 b76) (neg2 b84)
  have b47 : v 47 := u4x0 (d1129 v h) b94 (neg2 b64) (neg2 b84)
  exact u4x4 h.g2.c319 (neg2 b19) (neg2 b23) (neg2 b43) (neg2 b47)

theorem d2591 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 13 ∨ ¬ v 74 ∨ ¬ v 14 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  exact u4x4 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25) (neg2 b26)

theorem d2592 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 14 ∨ ¬ v 79 ∨ ¬ v 85 ∨ v 75 ∨ ¬ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u4x0 (d2479 v h) b76 (neg2 b79) b75
  have b57 : ¬ v 57 := u5x0 (d2591 v h) (neg2 b13) (neg2 b74) (neg2 b14) (neg2 b85)
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b95 : v 95 := u7x0 (d2582 v h) b94 (neg2 b74) (neg2 b13) (neg2 b14) (neg2 b85) b4
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g1.c241 (neg2 b13) (neg2 b14) (neg2 b37) (neg2 b38)

theorem d2593 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 49 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u4x4 h.g0.c11 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d2594 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b53 : ¬ v 53 := u8x0 (d2590 v h) (neg2 b90) (neg2 b85) (neg2 b51) b75 (neg2 b92) b4 b86
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b50 : ¬ v 50 := u5x2 (d1150 v h) (neg2 b92) (neg2 b2) (neg2 b14) (neg2 b54)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b76 : v 76 := u7x0 (d2592 v h) (neg2 b14) (neg2 b79) (neg2 b85) b75 (neg2 b92) b4
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b99 : ¬ v 99 := u3x0 h.g4.c575 (neg2 b77) b1
  have b116 : ¬ v 116 := u3x0 h.g5.c700 (neg2 b77) b1
  have b133 : ¬ v 133 := u3x0 h.g6.c825 (neg2 b77) b1
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b19 : v 19 := u8x0 (d2012 v h) b133 b99 b116 (neg2 b56) b97 b114 b131
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  have b94 : ¬ v 94 := u5x0 (d2593 v h) (neg2 b6) (neg2 b5) (neg2 b49) (neg2 b51)
  have b95 : v 95 := u7x0 (d2589 v h) b94 (neg2 b5) (neg2 b90) (neg2 b2) (neg2 b85) b4
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  exact u4x4 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b19) (neg2 b23)

theorem d2596 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 94 ∨ ¬ v 89 ∨ v 90 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b64 : v 64 := u5x3 (d1675 v h) (neg2 b85) b90 b1 (neg2 b74)
  have b61 : ¬ v 61 := u4x1 (d1726 v h) (neg2 b51) (neg2 b94) (neg2 b74)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b39 : v 39 := u3x2 h.g3.c497 (neg2 b89) (neg2 b62)
  exact u4x4 h.g2.c415 (neg2 b39) (neg2 b40) (neg2 b45) (neg2 b46)

theorem d2597 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 77 ∨ v 75 ∨ ¬ v 92 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  exact u7x7 (d2070 v h) (neg2 b77) b103 b120 b137 b88 (neg2 b92) b5

theorem d2598 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 9 ∨ v 93 ∨ ¬ v 94 ∨ ¬ v 89 ∨ ¬ v 2 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u8x8 (d1193 v h) (neg2 b94) (neg2 b45) (neg2 b64) b93 (neg2 b89) (neg2 b85) (neg2 b2) (neg2 b9)

theorem d2599 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 93 ∨ ¬ v 85 ∨ ¬ v 94 ∨ ¬ v 89 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : ¬ v 64 := u7x0 (d2598 v h) (neg2 b9) b93 (neg2 b94) (neg2 b89) (neg2 b2) (neg2 b85)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g0.c98 (neg2 b2) (neg2 b9) (neg2 b44) (neg2 b47)

theorem d2600 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 90 ∨ ¬ v 2 ∨ ¬ v 85 ∨ v 134 ∨ v 117 ∨ v 100 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 92 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b74 : ¬ v 74 := u7x0 (d2596 v h) (neg2 b94) (neg2 b89) b90 (neg2 b85) (neg2 b51) (neg2 b92)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u5x0 (d2597 v h) (neg2 b77) b75 (neg2 b92) b88
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b80 : ¬ v 80 := u8x7 (d1774 v h) b20 b100 b134 b117 b118 b101 b135
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b9 : ¬ v 9 := u6x0 (d2599 v h) b93 (neg2 b85) (neg2 b94) (neg2 b89) (neg2 b2)
  have b49 : ¬ v 49 := u3x1 h.g4.c534 (neg2 b94) b9
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b39 : ¬ v 39 := u6x0 (d2586 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b85) (neg2 b92)
  have b60 : ¬ v 60 := u5x0 (d2316 v h) (neg2 b89) (neg2 b7) (neg2 b92) (neg2 b5)
  have b62 : ¬ v 62 := u3x1 h.g3.c497 (neg2 b89) b39
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b41 : v 41 := u3x2 h.g4.c539 (neg2 b94) (neg2 b61)
  exact u4x4 h.g2.c383 (neg2 b32) (neg2 b35) (neg2 b38) (neg2 b41)

theorem d2601 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 89 ∨ v 90 ∨ ¬ v 85 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b64 : v 64 := u5x3 (d1675 v h) (neg2 b85) b90 b1 (neg2 b74)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b58 : ¬ v 58 := u4x1 (d2266 v h) (neg2 b64) (neg2 b89) (neg2 b92)
  have b60 : ¬ v 60 := u5x0 (d1127 v h) (neg2 b46) (neg2 b92) (neg2 b45) (neg2 b89)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u4x4 h.g2.c331 (neg2 b25) (neg2 b26) (neg2 b31) (neg2 b32)

theorem d2602 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 5 ∨ v 94 ∨ ¬ v 89 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b15 : ¬ v 15 := u4x1 (d2264 v h) (neg2 b64) (neg2 b89) (neg2 b92)
  have b58 : ¬ v 58 := u4x1 (d2266 v h) (neg2 b64) (neg2 b89) (neg2 b92)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  exact u5x5 (d1648 v h) b27 b15 (neg2 b89) (neg2 b81) (neg2 b54)

theorem d2604 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 5 ∨ v 94 ∨ ¬ v 89 ∨ ¬ v 2 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b58 : ¬ v 58 := u5x0 (d1909 v h) (neg2 b92) (neg2 b89) (neg2 b7) (neg2 b5)
  have b15 : ¬ v 15 := u4x2 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b16)
  have b81 : ¬ v 81 := u8x0 (d1908 v h) (neg2 b92) (neg2 b16) b15 (neg2 b89) (neg2 b7) (neg2 b5) (neg2 b2)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2605 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 15 ∨ ¬ v 5 ∨ v 94 ∨ ¬ v 89 ∨ ¬ v 2 ∨ ¬ v 85 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  exact u5x5 (d1648 v h) b27 b15 (neg2 b89) (neg2 b81) (neg2 b54)

theorem d2606 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 51 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b75 : ¬ v 75 := u4x0 (d2580 v h) b4 b88 b86
  have b92 : v 92 := u4x0 (d2557 v h) b4 b86 b88
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b90 : ¬ v 90 := u7x0 (d2594 v h) (neg2 b85) (neg2 b51) b75 (neg2 b92) b4 b86
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b94 : ¬ v 94 := u11x0 (d2600 v h) b90 (neg2 b2) (neg2 b85) b134 b117 b100 (neg2 b51) b75 (neg2 b92) b88
  have b74 : ¬ v 74 := u5x0 (d2601 v h) (neg2 b89) b90 (neg2 b85) (neg2 b92)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u5x0 (d2597 v h) (neg2 b77) b75 (neg2 b92) b88
  have b64 : ¬ v 64 := u7x0 (d2602 v h) (neg2 b5) b94 (neg2 b89) (neg2 b2) (neg2 b85) (neg2 b92)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b7 : ¬ v 7 := u6x0 (d2604 v h) (neg2 b5) b94 (neg2 b89) (neg2 b2) (neg2 b92)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  have b19 : v 19 := u6x0 (d1694 v h) b1 (neg2 b77) b132 (neg2 b49) (neg2 b56)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b95 : v 95 := u8x0 (d2605 v h) b15 (neg2 b5) b94 (neg2 b89) (neg2 b2) (neg2 b85) b4
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  exact u4x4 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b19) (neg2 b23)

theorem d2607 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 90 ∨ ¬ v 51 ∨ v 75 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u4x0 (d2479 v h) b76 (neg2 b79) b75
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b53 : ¬ v 53 := u5x3 (d2581 v h) (neg2 b94) (neg2 b3) (neg2 b13) (neg2 b51)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b54 : v 54 := u2x1 h.g2.c423 b53
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d2608 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 92 ∨ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b5 : v 5 := u7x0 (d2607 v h) (neg2 b94) (neg2 b6) (neg2 b90) (neg2 b51) b75 b88
  have b49 : ¬ v 49 := u5x3 (d2593 v h) (neg2 b94) (neg2 b6) (neg2 b5) (neg2 b51)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b2 : v 2 := u7x6 (d2254 v h) (neg2 b50) (neg2 b78) b134 b117 b100 b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b54 : ¬ v 54 := u5x4 (d1150 v h) (neg2 b92) (neg2 b2) (neg2 b50) (neg2 b14)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  exact u5x5 (d2581 v h) (neg2 b94) (neg2 b3) (neg2 b13) (neg2 b53) (neg2 b51)

theorem d2610 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 94 ∨ ¬ v 90 ∨ ¬ v 78 ∨ v 85 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u5x0 (d2257 v h) (neg2 b51) (neg2 b78) b4 (neg2 b56)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u4x0 (d2479 v h) b76 (neg2 b79) b75
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b96 : ¬ v 96 := u5x0 (d2255 v h) (neg2 b13) (neg2 b79) (neg2 b3) (neg2 b78)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b17 : ¬ v 17 := u4x1 h.g1.c203 (neg2 b14) (neg2 b20) (neg2 b23)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b54 : ¬ v 54 := u3x1 h.g4.c544 (neg2 b95) b17
  have b39 : ¬ v 39 := u4x3 h.g1.c167 (neg2 b3) (neg2 b6) (neg2 b37)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b103 : ¬ v 103 := u3x0 h.g5.c614 (neg2 b61) b39
  have b137 : ¬ v 137 := u3x0 h.g6.c865 (neg2 b61) b39
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  exact u14x14 (d2259 v h) (neg2 b90) b94 (neg2 b78) (neg2 b74) b134 b117 b100 b85 b103 b120 b137 b75 b4 (neg2 b92)

theorem d2611 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 87 ∨ v 85 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 92 ∨ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b20 : v 20 := u5x0 (d2257 v h) (neg2 b51) (neg2 b78) b4 (neg2 b56)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b94 : ¬ v 94 := u8x0 (d2608 v h) (neg2 b90) (neg2 b78) (neg2 b51) b75 (neg2 b92) b4 b88
  have b76 : v 76 := u9x0 (d2610 v h) b94 (neg2 b90) (neg2 b78) b85 (neg2 b51) b75 (neg2 b92) b4
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b19 : ¬ v 19 := u5x3 (d1797 v h) (neg2 b79) (neg2 b76) (neg2 b87) (neg2 b20)
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b2 : v 2 := u3x2 h.g3.c475 (neg2 b87) (neg2 b77)
  have b96 : ¬ v 96 := u5x0 (d2255 v h) (neg2 b13) (neg2 b79) (neg2 b3) (neg2 b78)
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b49 : ¬ v 49 := u6x4 (d1694 v h) b19 b1 (neg2 b77) b132 (neg2 b56)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b50 : v 50 := u2x1 h.g2.c421 b49
  exact u5x5 (d1525 v h) (neg2 b95) (neg2 b2) (neg2 b56) (neg2 b50) (neg2 b20)

theorem d2612 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 118 ∨ ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b44 : v 44 := u3x2 h.g5.c723 (neg2 b118) (neg2 b64)
  exact u4x4 h.g1.c262 (neg2 b14) (neg2 b16) (neg2 b44) (neg2 b46)

theorem d2613 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 94 ∨ ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 78 ∨ ¬ v 51 ∨ ¬ v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b61 : ¬ v 61 := u4x1 (d1726 v h) (neg2 b51) (neg2 b94) (neg2 b74)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b38 : ¬ v 38 := u4x2 h.g1.c247 (neg2 b14) (neg2 b16) (neg2 b40)
  have b101 : ¬ v 101 := u3x0 h.g4.c597 (neg2 b62) b38
  have b135 : ¬ v 135 := u3x0 h.g6.c848 (neg2 b62) b38
  have b118 : v 118 := u6x2 (d2110 v h) b4 (neg2 b78) (neg2 b51) b101 b135
  have b64 : ¬ v 64 := u5x0 (d2612 v h) (neg2 b118) (neg2 b14) (neg2 b16) (neg2 b92)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g1.c184 (neg2 b3) (neg2 b10) (neg2 b43) (neg2 b47)

theorem d2614 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 51 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : v 92 := u4x0 (d2557 v h) b4 b86 b88
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b75 : ¬ v 75 := u4x0 (d2580 v h) b4 b88 b86
  have b85 : ¬ v 85 := u5x0 (d2606 v h) (neg2 b51) b4 b88 b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b90 : ¬ v 90 := u8x0 (d2611 v h) (neg2 b87) b85 (neg2 b51) b75 (neg2 b92) b4 b88
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b20 : v 20 := u5x0 (d2257 v h) (neg2 b51) (neg2 b78) b4 (neg2 b56)
  have b2 : v 2 := u5x4 (d2372 v h) b75 b74 b4 b86
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b20) (neg2 b21)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  exact u5x5 (d2597 v h) b5 (neg2 b77) b75 (neg2 b92) b88

theorem d2615 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u4x0 (d2580 v h) b4 b88 b86
  have b92 : v 92 := u4x0 (d2557 v h) b4 b86 b88
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b85 : ¬ v 85 := u5x0 (d2606 v h) (neg2 b51) b4 b88 b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b20 : v 20 := u5x0 (d2257 v h) (neg2 b51) (neg2 b78) b4 (neg2 b56)
  have b90 : ¬ v 90 := u8x0 (d2611 v h) (neg2 b87) b85 (neg2 b51) b75 (neg2 b92) b4 b88
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b14 : v 14 := u5x1 (d2037 v h) (neg2 b54) (neg2 b51) b85 b4
  have b15 : ¬ v 15 := u4x1 h.g1.c201 (neg2 b14) (neg2 b20) (neg2 b21)
  have b74 : v 74 := u5x0 (d2614 v h) (neg2 b51) b4 b88 b86
  have b94 : ¬ v 94 := u8x1 (d2613 v h) (neg2 b74) (neg2 b14) (neg2 b16) (neg2 b78) (neg2 b51) (neg2 b92) b4
  have b26 : v 26 := u6x0 (d2042 v h) b94 (neg2 b92) (neg2 b51) b85 b4
  have b58 : ¬ v 58 := u5x2 (d1597 v h) (neg2 b89) (neg2 b26) (neg2 b20) (neg2 b56)
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b81 : ¬ v 81 := u5x3 (d1648 v h) b27 b15 (neg2 b89) (neg2 b54)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2616 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 14 ∨ ¬ v 79 ∨ ¬ v 26 ∨ ¬ v 57 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u4x0 (d2479 v h) b76 (neg2 b79) b75
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  exact u4x4 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25) (neg2 b26)

theorem d2617 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 87 ∨ ¬ v 52 ∨ v 75 ∨ ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b76 : v 76 := u6x0 (d2616 v h) (neg2 b14) (neg2 b79) (neg2 b26) (neg2 b57) b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b99 : ¬ v 99 := u3x0 h.g4.c575 (neg2 b77) b1
  have b116 : ¬ v 116 := u3x0 h.g5.c700 (neg2 b77) b1
  have b133 : ¬ v 133 := u3x0 h.g6.c825 (neg2 b77) b1
  have b2 : v 2 := u3x2 h.g3.c475 (neg2 b87) (neg2 b77)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b19 : v 19 := u8x0 (d2012 v h) b133 b99 b116 (neg2 b56) b97 b114 b131
  have b21 : ¬ v 21 := u4x3 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19)
  have b104 : ¬ v 104 := u5x0 (d1813 v h) (neg2 b19) (neg2 b56) (neg2 b3) (neg2 b52)
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2618 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 8 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b39 : v 39 := u3x2 h.g3.c497 (neg2 b89) (neg2 b62)
  exact u4x4 h.g1.c175 (neg2 b6) (neg2 b8) (neg2 b39) (neg2 b40)

theorem d2619 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 61 ∨ ¬ v 63 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  exact u5x5 (d1213 v h) (neg2 b61) (neg2 b43) (neg2 b74) (neg2 b94) (neg2 b47)

theorem d2620 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b51 : ¬ v 51 := u4x0 (d2615 v h) b4 b88 b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b92 : v 92 := u4x0 (d2557 v h) b4 b86 b88
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b75 : ¬ v 75 := u4x0 (d2580 v h) b4 b88 b86
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b26 : v 26 := u5x1 (d2182 v h) b4 (neg2 b57) (neg2 b52) b86
  have b90 : ¬ v 90 := u7x0 (d2617 v h) (neg2 b26) (neg2 b57) (neg2 b87) (neg2 b52) b75 (neg2 b56)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b64 : ¬ v 64 := u4x0 (d2268 v h) (neg2 b52) (neg2 b89) (neg2 b92)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b62 : ¬ v 62 := u5x0 (d2618 v h) (neg2 b6) (neg2 b89) (neg2 b8) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b74 : ¬ v 74 := u4x0 (d2619 v h) (neg2 b61) (neg2 b63) (neg2 b94)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b5 : v 5 := u5x0 (d2597 v h) (neg2 b77) b75 (neg2 b92) b88
  have b19 : ¬ v 19 := u5x1 (d1814 v h) (neg2 b89) (neg2 b56) (neg2 b3) (neg2 b52)
  have b7 : ¬ v 7 := u4x1 h.g0.c10 (neg2 b5) (neg2 b6) (neg2 b8)
  have b49 : ¬ v 49 := u6x4 (d1694 v h) b19 b1 (neg2 b77) b132 (neg2 b56)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  exact u2x2 h.g2.c421 b49 b50

theorem d2621 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 90 ∨ v 94 ∨ ¬ v 78 ∨ ¬ v 52 ∨ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u4x0 (d2479 v h) b76 (neg2 b79) b75
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b3 : v 3 := u5x0 (d1636 v h) b1 (neg2 b78) (neg2 b49) (neg2 b52)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b16 : ¬ v 16 := u4x3 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b13)
  have b95 : v 95 := u7x1 (d2224 v h) b94 (neg2 b13) (neg2 b3) (neg2 b52) (neg2 b78) (neg2 b79)
  have b54 : ¬ v 54 := u3x1 h.g3.c519 (neg2 b92) b16
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b64 : ¬ v 64 := u4x3 (d1505 v h) (neg2 b95) (neg2 b92) (neg2 b52)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b121 : ¬ v 121 := u2x0 h.g5.c741 b62
  have b21 : ¬ v 21 := u4x2 h.g0.c131 (neg2 b6) (neg2 b10) (neg2 b23)
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b104 : v 104 := u6x5 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138
  exact u3x3 h.g5.c620 (neg2 b104) (neg2 b56) b21

theorem d2622 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 94 ∨ ¬ v 78 ∨ ¬ v 52 ∨ v 75 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b6 : v 6 := u3x2 h.g3.c501 (neg2 b90) (neg2 b78)
  have b76 : v 76 := u7x0 (d2621 v h) (neg2 b90) b94 (neg2 b78) (neg2 b52) b75 (neg2 b92)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b95 : v 95 := u7x1 (d2224 v h) b94 (neg2 b13) (neg2 b3) (neg2 b52) (neg2 b78) (neg2 b79)
  have b50 : ¬ v 50 := u9x7 (d2525 v h) b94 (neg2 b13) (neg2 b6) (neg2 b79) (neg2 b78) (neg2 b3) (neg2 b52) (neg2 b5)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b64 : ¬ v 64 := u4x3 (d1505 v h) (neg2 b95) (neg2 b92) (neg2 b52)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b19 : ¬ v 19 := u4x2 h.g0.c124 (neg2 b3) (neg2 b10) (neg2 b23)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  exact u6x6 (d1694 v h) b19 b1 (neg2 b77) b132 (neg2 b49) (neg2 b56)

theorem d2623 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 6 ∨ ¬ v 78 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b3 : v 3 := u5x0 (d1636 v h) b1 (neg2 b78) (neg2 b49) (neg2 b52)
  exact u4x4 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d2624 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : v 92 := u4x0 (d2557 v h) b4 b86 b88
  have b75 : ¬ v 75 := u4x0 (d2580 v h) b4 b88 b86
  have b51 : ¬ v 51 := u4x0 (d2615 v h) b4 b88 b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b94 : ¬ v 94 := u4x0 (d2620 v h) b4 b88 b86
  have b90 : ¬ v 90 := u6x0 (d2622 v h) b94 (neg2 b78) (neg2 b52) b75 (neg2 b92)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b58 : ¬ v 58 := u5x0 (d2181 v h) (neg2 b89) (neg2 b6) (neg2 b8) (neg2 b92)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b15 : ¬ v 15 := u4x2 h.g0.c115 (neg2 b6) (neg2 b8) (neg2 b16)
  have b26 : v 26 := u5x1 (d2182 v h) b4 (neg2 b57) (neg2 b52) b86
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b74 : ¬ v 74 := u6x0 (d2623 v h) (neg2 b27) (neg2 b57) (neg2 b6) (neg2 b78) (neg2 b52)
  have b2 : v 2 := u5x4 (d2372 v h) b75 b74 b4 b86
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b5 : ¬ v 5 := u4x1 h.g0.c51 (neg2 b2) (neg2 b26) (neg2 b27)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  exact u5x5 (d2597 v h) b5 (neg2 b77) b75 (neg2 b92) b88

theorem d2625 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 85 ∨ ¬ v 94 ∨ ¬ v 51 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  exact u5x5 (d2102 v h) (neg2 b94) (neg2 b4) (neg2 b14) (neg2 b53) (neg2 b51)

theorem d2626 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 94 ∨ ¬ v 90 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b55 : ¬ v 55 := u5x0 (d2076 v h) (neg2 b10) (neg2 b94) (neg2 b85) (neg2 b4)
  have b91 : ¬ v 91 := u4x1 (d2226 v h) (neg2 b57) (neg2 b85) (neg2 b4)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b53 : ¬ v 53 := u5x0 (d2625 v h) (neg2 b85) (neg2 b94) (neg2 b51) (neg2 b4)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u8x8 (d2233 v h) (neg2 b57) b15 (neg2 b85) (neg2 b4) (neg2 b79) b138 b104 b121

theorem d2627 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 13 ∨ ¬ v 79 ∨ ¬ v 51 ∨ ¬ v 50 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d2628 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 85 ∨ ¬ v 90 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : ¬ v 94 := u7x1 (d2626 v h) (neg2 b85) (neg2 b90) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b3 : ¬ v 3 := u4x0 h.g0.c106 (neg2 b4) (neg2 b13) (neg2 b14)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b15 : ¬ v 15 := u9x0 (d2436 v h) b114 b131 b97 (neg2 b13) (neg2 b85) (neg2 b14) (neg2 b90) (neg2 b75)
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b26 : ¬ v 26 := u4x3 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b121 : ¬ v 121 := u5x0 (d1704 v h) (neg2 b25) (neg2 b19) (neg2 b58) (neg2 b56)
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  exact u6x6 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138 b104

theorem d2629 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 54 ∨ v 94 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b95 : ¬ v 95 := u3x0 h.g4.c544 (neg2 b54) b17
  have b96 : ¬ v 96 := u3x0 h.g4.c552 (neg2 b79) b17
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2630 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 55 ∨ ¬ v 54 ∨ ¬ v 85 ∨ ¬ v 79 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u8x8 (d2232 v h) (neg2 b55) b15 (neg2 b85) (neg2 b4) (neg2 b79) b138 b104 b121

theorem d2631 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 85 ∨ ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b3 : ¬ v 3 := u4x0 h.g0.c106 (neg2 b4) (neg2 b13) (neg2 b14)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  exact u9x9 (d2436 v h) (neg2 b15) b114 b131 b97 (neg2 b13) (neg2 b85) (neg2 b14) (neg2 b90) (neg2 b75)

theorem d2632 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 14 ∨ ¬ v 15 ∨ ¬ v 55 ∨ ¬ v 54 ∨ v 94 ∨ ¬ v 90 ∨ v 92 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b17 : v 17 := u4x0 (d2629 v h) (neg2 b54) b94 (neg2 b79)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b80 : ¬ v 80 := u3x1 (d2495 v h) b19 (neg2 b75)
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b27 : ¬ v 27 := u4x3 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25)
  have b62 : v 62 := u5x2 (d1546 v h) b14 (neg2 b91) (neg2 b54) (neg2 b79)
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b41 : ¬ v 41 := u4x3 h.g1.c244 (neg2 b13) (neg2 b17) (neg2 b37)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  exact u3x3 h.g4.c547 (neg2 b95) (neg2 b62) b41

theorem d2633 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 85 ∨ ¬ v 90 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b94 : ¬ v 94 := u7x1 (d2626 v h) (neg2 b85) (neg2 b90) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b53 : ¬ v 53 := u7x0 (d2628 v h) (neg2 b85) (neg2 b90) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b17 : v 17 := u4x0 (d2629 v h) (neg2 b54) b94 (neg2 b79)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b15 : v 15 := u6x0 (d2630 v h) (neg2 b55) (neg2 b54) (neg2 b85) (neg2 b79) (neg2 b4)
  have b14 : ¬ v 14 := u7x0 (d2631 v h) (neg2 b15) (neg2 b85) (neg2 b90) (neg2 b51) (neg2 b75) (neg2 b4)
  have b19 : v 19 := u9x0 (d2632 v h) b14 (neg2 b15) (neg2 b55) (neg2 b54) b94 (neg2 b90) b92 (neg2 b75)
  have b3 : ¬ v 3 := u4x0 h.g0.c121 (neg2 b4) (neg2 b19) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g1.c197 (neg2 b13) (neg2 b15) (neg2 b19)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b80 : ¬ v 80 := u3x1 h.g3.c502 (neg2 b90) b21
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b27 : ¬ v 27 := u4x3 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b62 : v 62 := u5x2 (d1546 v h) b14 (neg2 b91) (neg2 b54) (neg2 b79)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b41 : ¬ v 41 := u4x3 h.g1.c244 (neg2 b13) (neg2 b17) (neg2 b37)
  exact u3x3 h.g4.c547 (neg2 b95) (neg2 b62) b41

theorem d2634 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b87 : ¬ v 87 := u6x0 (d2627 v h) (neg2 b13) (neg2 b79) (neg2 b51) (neg2 b50) (neg2 b4)
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b94 : ¬ v 94 := u7x1 (d2626 v h) (neg2 b85) (neg2 b90) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b53 : ¬ v 53 := u7x0 (d2628 v h) (neg2 b85) (neg2 b90) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b17 : v 17 := u4x0 (d2629 v h) (neg2 b54) b94 (neg2 b79)
  have b55 : ¬ v 55 := u7x0 (d2633 v h) (neg2 b85) (neg2 b90) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b23 : ¬ v 23 := u4x3 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b19)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  exact u4x4 (d1780 v h) b23 b94 (neg2 b56) (neg2 b80)

theorem d2635 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 89 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b55 : ¬ v 55 := u5x0 (d2076 v h) (neg2 b10) (neg2 b94) (neg2 b85) (neg2 b4)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b60 : ¬ v 60 := u5x0 (d2517 v h) (neg2 b21) (neg2 b19) (neg2 b89) (neg2 b75)
  have b64 : ¬ v 64 := u5x0 (d2518 v h) (neg2 b21) (neg2 b19) (neg2 b89) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b63 : v 63 := u2x0 h.g2.c428 b64
  exact u4x4 (d2577 v h) (neg2 b94) (neg2 b85) (neg2 b63) (neg2 b59)

theorem d2637 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 15 ∨ ¬ v 55 ∨ v 94 ∨ ¬ v 85 ∨ ¬ v 89 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b80 : ¬ v 80 := u3x1 (d2495 v h) b19 (neg2 b75)
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b27 : ¬ v 27 := u4x3 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25)
  have b57 : ¬ v 57 := u4x0 (d2226 v h) (neg2 b91) (neg2 b85) (neg2 b4)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  exact u2x2 h.g2.c425 b57 b58

theorem d2638 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 55 ∨ ¬ v 85 ∨ ¬ v 89 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b94 : ¬ v 94 := u6x0 (d2635 v h) (neg2 b85) (neg2 b89) (neg2 b51) (neg2 b75) (neg2 b4)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b19 : v 19 := u9x0 (d2637 v h) (neg2 b15) (neg2 b55) b94 (neg2 b85) (neg2 b89) b92 (neg2 b75) (neg2 b4)
  have b3 : ¬ v 3 := u4x0 h.g0.c121 (neg2 b4) (neg2 b19) (neg2 b20)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b27 : ¬ v 27 := u4x3 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  exact u2x2 h.g2.c425 b57 b58

theorem d2639 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 55 ∨ ¬ v 85 ∨ ¬ v 89 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b94 : ¬ v 94 := u6x0 (d2635 v h) (neg2 b85) (neg2 b89) (neg2 b51) (neg2 b75) (neg2 b4)
  have b80 : ¬ v 80 := u3x1 (d2495 v h) b19 (neg2 b75)
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b57 : ¬ v 57 := u4x0 (d2226 v h) (neg2 b91) (neg2 b85) (neg2 b4)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b64 : ¬ v 64 := u5x0 (d2508 v h) (neg2 b27) (neg2 b25) (neg2 b89) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g1.c187 (neg2 b4) (neg2 b8) (neg2 b44) (neg2 b46)

theorem d2640 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 85 ∨ ¬ v 89 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : ¬ v 94 := u6x0 (d2635 v h) (neg2 b85) (neg2 b89) (neg2 b51) (neg2 b75) (neg2 b4)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b15 : ¬ v 15 := u8x0 (d2638 v h) (neg2 b55) (neg2 b85) (neg2 b89) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b19 : v 19 := u8x0 (d2639 v h) (neg2 b55) (neg2 b85) (neg2 b89) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b3 : ¬ v 3 := u4x0 h.g0.c121 (neg2 b4) (neg2 b19) (neg2 b20)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b64 : ¬ v 64 := u5x0 (d2508 v h) (neg2 b27) (neg2 b25) (neg2 b89) (neg2 b75)
  have b21 : ¬ v 21 := u4x1 h.g1.c272 (neg2 b19) (neg2 b25) (neg2 b27)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b91 : v 91 := u6x2 (d1869 v h) b21 b121 b104 (neg2 b89) b138
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  exact u4x4 h.g1.c187 (neg2 b4) (neg2 b8) (neg2 b44) (neg2 b46)

theorem d2641 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 89 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b94 : ¬ v 94 := u6x0 (d2635 v h) (neg2 b85) (neg2 b89) (neg2 b51) (neg2 b75) (neg2 b4)
  have b55 : ¬ v 55 := u7x0 (d2640 v h) (neg2 b85) (neg2 b89) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b17 : ¬ v 17 := u4x1 h.g1.c199 (neg2 b13) (neg2 b19) (neg2 b23)
  have b95 : ¬ v 95 := u3x0 h.g4.c544 (neg2 b54) b17
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b57 : ¬ v 57 := u7x2 (d2578 v h) b94 b95 (neg2 b21) (neg2 b89) (neg2 b19) (neg2 b75)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  exact u4x4 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25) (neg2 b27)

theorem d2642 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 78 ∨ ¬ v 89 ∨ ¬ v 51 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b6 : ¬ v 6 := u5x1 (d2514 v h) (neg2 b60) (neg2 b3) (neg2 b89) (neg2 b75)
  have b15 : ¬ v 15 := u4x1 h.g1.c227 (neg2 b13) (neg2 b31) (neg2 b33)
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b139 : ¬ v 139 := u3x0 h.g6.c876 (neg2 b78) b6
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d2643 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 59 ∨ ¬ v 87 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b55 : ¬ v 55 := u7x4 (d2298 v h) (neg2 b94) (neg2 b51) (neg2 b87) (neg2 b59) b92 (neg2 b4)
  have b91 : ¬ v 91 := u4x1 (d2162 v h) (neg2 b94) (neg2 b51) (neg2 b59)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : ¬ v 20 := u4x3 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19)
  exact u3x3 h.g3.c477 (neg2 b87) (neg2 b80) b20

theorem d2644 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 55 ∨ ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b59 : v 59 := u5x0 (d2642 v h) (neg2 b78) (neg2 b89) (neg2 b51) (neg2 b75)
  have b94 : ¬ v 94 := u7x0 (d2643 v h) (neg2 b59) (neg2 b87) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b5 : v 5 := u3x2 h.g3.c492 (neg2 b89) (neg2 b50)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b80 : ¬ v 80 := u3x1 (d2495 v h) b19 (neg2 b75)
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b26 : ¬ v 26 := u4x3 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b25)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b28 : ¬ v 28 := u4x3 h.g0.c138 (neg2 b3) (neg2 b8) (neg2 b25)
  have b31 : ¬ v 31 := u4x2 h.g1.c153 (neg2 b3) (neg2 b8) (neg2 b34)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b57 : ¬ v 57 := u3x1 h.g3.c512 (neg2 b91) b28
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b15 : ¬ v 15 := u5x1 (d2305 v h) (neg2 b95) (neg2 b54) (neg2 b50) (neg2 b5)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b6 : ¬ v 6 := u4x1 h.g0.c137 (neg2 b3) (neg2 b25) (neg2 b27)
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  exact u8x8 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b6 b137

theorem d2645 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b59 : v 59 := u5x0 (d2642 v h) (neg2 b78) (neg2 b89) (neg2 b51) (neg2 b75)
  have b94 : ¬ v 94 := u7x0 (d2643 v h) (neg2 b59) (neg2 b87) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b5 : v 5 := u3x2 h.g3.c492 (neg2 b89) (neg2 b50)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b19 : v 19 := u8x0 (d2644 v h) (neg2 b55) (neg2 b87) (neg2 b89) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b20 : ¬ v 20 := u4x3 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19)
  have b80 : ¬ v 80 := u3x1 h.g3.c477 (neg2 b87) b20
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b31 : ¬ v 31 := u4x2 h.g1.c153 (neg2 b3) (neg2 b8) (neg2 b34)
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c138 (neg2 b3) (neg2 b8) (neg2 b25)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b57 : ¬ v 57 := u3x1 h.g3.c512 (neg2 b91) b28
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b15 : ¬ v 15 := u5x1 (d2305 v h) (neg2 b95) (neg2 b54) (neg2 b50) (neg2 b5)
  have b21 : ¬ v 21 := u4x1 h.g1.c272 (neg2 b19) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u4x1 h.g0.c137 (neg2 b3) (neg2 b25) (neg2 b27)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  exact u8x8 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b6 b137

theorem d2646 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 92 ∨ ¬ v 75 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b90 : ¬ v 90 := u6x0 (d2634 v h) (neg2 b51) b92 (neg2 b75) (neg2 b4) b86
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b85 : ¬ v 85 := u6x0 (d2641 v h) (neg2 b89) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b55 : ¬ v 55 := u7x0 (d2645 v h) (neg2 b87) (neg2 b89) (neg2 b51) b92 (neg2 b75) (neg2 b4)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b20 : ¬ v 20 := u4x3 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  exact u3x3 h.g3.c477 (neg2 b87) (neg2 b80) b20

theorem d2647 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 87 ∨ ¬ v 3 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d2648 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 75 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b51 : ¬ v 51 := u5x0 (d2646 v h) b92 (neg2 b75) b88 b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b79 : ¬ v 79 := u5x0 (d2647 v h) (neg2 b87) (neg2 b3) (neg2 b75) (neg2 b4)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b5 : v 5 := u3x2 h.g3.c492 (neg2 b89) (neg2 b50)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b60 : ¬ v 60 := u5x0 (d2514 v h) (neg2 b6) (neg2 b3) (neg2 b89) (neg2 b75)
  have b64 : ¬ v 64 := u5x0 (d2527 v h) (neg2 b6) (neg2 b89) (neg2 b3) (neg2 b75)
  have b81 : ¬ v 81 := u5x0 (d2528 v h) (neg2 b6) (neg2 b89) (neg2 b3) (neg2 b75)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b94 : v 94 := u7x0 (d2529 v h) b96 (neg2 b6) (neg2 b78) (neg2 b52) (neg2 b50) (neg2 b5)
  have b91 : ¬ v 91 := u4x2 (d1825 v h) (neg2 b59) (neg2 b94) (neg2 b63)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : ¬ v 19 := u4x2 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b21)
  exact u3x3 (d2495 v h) b19 (neg2 b80) (neg2 b75)

theorem d2649 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 13 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : ¬ v 53 := u5x0 (d2625 v h) (neg2 b85) (neg2 b94) (neg2 b51) (neg2 b4)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b60 : ¬ v 60 := u5x0 (d2563 v h) (neg2 b16) (neg2 b13) (neg2 b75) (neg2 b92)
  have b64 : ¬ v 64 := u5x0 (d2564 v h) (neg2 b16) (neg2 b13) (neg2 b75) (neg2 b92)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b63 : v 63 := u2x0 h.g2.c428 b64
  exact u4x4 (d2577 v h) (neg2 b94) (neg2 b85) (neg2 b63) (neg2 b59)

theorem d2650 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 90 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b94 : ¬ v 94 := u7x0 (d2649 v h) (neg2 b13) (neg2 b85) (neg2 b51) (neg2 b92) (neg2 b75) (neg2 b4)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b3 : ¬ v 3 := u4x0 h.g0.c106 (neg2 b4) (neg2 b13) (neg2 b14)
  have b15 : ¬ v 15 := u7x1 (d2631 v h) (neg2 b14) (neg2 b85) (neg2 b90) (neg2 b51) (neg2 b75) (neg2 b4)
  have b60 : ¬ v 60 := u7x0 (d2572 v h) b94 (neg2 b85) (neg2 b13) (neg2 b14) (neg2 b75) (neg2 b92)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b121 : ¬ v 121 := u5x0 (d1704 v h) (neg2 b25) (neg2 b19) (neg2 b58) (neg2 b56)
  have b138 : v 138 := u6x4 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b104
  have b5 : v 5 := u3x2 h.g6.c867 (neg2 b138) (neg2 b50)
  have b27 : v 27 := u3x2 h.g6.c871 (neg2 b138) (neg2 b58)
  exact u4x4 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b27) (neg2 b28)

theorem d2651 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 32 ∨ v 138 ∨ v 104 ∨ ¬ v 59 ∨ ¬ v 54 ∨ v 94 ∨ ¬ v 79 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b31 : ¬ v 31 := u4x2 h.g1.c151 (neg2 b3) (neg2 b4) (neg2 b32)
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b15 : ¬ v 15 := u4x1 h.g1.c212 (neg2 b13) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u4x1 h.g0.c137 (neg2 b3) (neg2 b25) (neg2 b27)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  exact u7x7 (d2077 v h) b6 b15 (neg2 b79) b138 b104 b121 (neg2 b51)

theorem d2652 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 92 ∨ ¬ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b94 : ¬ v 94 := u7x0 (d2649 v h) (neg2 b13) (neg2 b85) (neg2 b51) (neg2 b92) (neg2 b75) (neg2 b4)
  have b53 : ¬ v 53 := u7x0 (d2650 v h) (neg2 b90) (neg2 b85) (neg2 b51) (neg2 b92) (neg2 b75) (neg2 b4)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b17 : v 17 := u4x0 (d2629 v h) (neg2 b54) b94 (neg2 b79)
  have b60 : ¬ v 60 := u5x0 (d2563 v h) (neg2 b16) (neg2 b13) (neg2 b75) (neg2 b92)
  have b64 : ¬ v 64 := u5x0 (d2564 v h) (neg2 b16) (neg2 b13) (neg2 b75) (neg2 b92)
  have b9 : ¬ v 9 := u5x3 (d1138 v h) (neg2 b92) (neg2 b17) (neg2 b50) (neg2 b54)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b3 : ¬ v 3 := u12x0 (d2651 v h) (neg2 b27) (neg2 b32) b138 b104 (neg2 b59) (neg2 b54) b94 (neg2 b79) (neg2 b51) (neg2 b75) (neg2 b4)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b28 : ¬ v 28 := u4x3 h.g1.c213 (neg2 b13) (neg2 b16) (neg2 b25)
  have b15 : ¬ v 15 := u4x1 h.g1.c212 (neg2 b13) (neg2 b25) (neg2 b27)
  have b58 : ¬ v 58 := u3x1 h.g3.c520 (neg2 b92) b28
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b57 : v 57 := u2x0 h.g2.c425 b58
  exact u8x8 (d2233 v h) (neg2 b57) b15 (neg2 b85) (neg2 b4) (neg2 b79) b138 b104 b121

theorem d2653 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 92 ∨ ¬ v 75 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b90 : ¬ v 90 := u6x0 (d2652 v h) (neg2 b85) (neg2 b51) (neg2 b92) (neg2 b75) (neg2 b4)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b5 : v 5 := u3x2 h.g3.c492 (neg2 b89) (neg2 b50)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b58 : ¬ v 58 := u5x0 (d1909 v h) (neg2 b92) (neg2 b89) (neg2 b7) (neg2 b5)
  have b94 : ¬ v 94 := u6x0 (d2635 v h) (neg2 b85) (neg2 b89) (neg2 b51) (neg2 b75) (neg2 b4)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  exact u7x7 (d2578 v h) b94 b95 (neg2 b57) (neg2 b21) (neg2 b89) (neg2 b19) (neg2 b75)

theorem d2654 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 75 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : v 92 := u4x0 (d2648 v h) (neg2 b75) b88 b86
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b85 : ¬ v 85 := u6x0 (d2653 v h) (neg2 b51) (neg2 b92) (neg2 b75) (neg2 b4) b88
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b79 : ¬ v 79 := u5x0 (d2647 v h) (neg2 b87) (neg2 b3) (neg2 b75) (neg2 b4)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b5 : v 5 := u3x2 h.g3.c492 (neg2 b89) (neg2 b50)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b60 : ¬ v 60 := u5x0 (d2316 v h) (neg2 b89) (neg2 b7) (neg2 b92) (neg2 b5)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b15 : ¬ v 15 := u4x2 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b16)
  have b6 : ¬ v 6 := u4x1 h.g0.c122 (neg2 b3) (neg2 b19) (neg2 b21)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  exact u8x8 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b6 b137

theorem d2655 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b92 : v 92 := u4x0 (d2648 v h) (neg2 b75) b88 b86
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b51 : ¬ v 51 := u4x0 (d2654 v h) (neg2 b75) b88 b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b89 : ¬ v 89 := u5x0 (d1814 v h) (neg2 b19) (neg2 b56) (neg2 b3) (neg2 b52)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b79 : ¬ v 79 := u5x0 (d2647 v h) (neg2 b87) (neg2 b3) (neg2 b75) (neg2 b4)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  exact u2x2 h.g3.c499 (neg2 b90) b79

theorem d2656 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 21 ∨ ¬ v 80 ∨ ¬ v 54 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 79 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b26)
  have b74 : ¬ v 74 := u3x0 h.g2.c437 (neg2 b57) b25
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b6 : ¬ v 6 := u4x1 h.g0.c122 (neg2 b3) (neg2 b19) (neg2 b21)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u7x7 (d2077 v h) b6 b15 (neg2 b79) b138 b104 b121 (neg2 b51)

theorem d2657 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 92 ∨ ¬ v 90 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b75 : ¬ v 75 := u3x0 (d2655 v h) b88 b86
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b91 : ¬ v 91 := u5x1 (d2533 v h) (neg2 b94) (neg2 b51) b75 b86
  have b53 : ¬ v 53 := u5x0 (d2625 v h) (neg2 b85) (neg2 b94) (neg2 b51) (neg2 b4)
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b3 : ¬ v 3 := u10x0 (d2656 v h) (neg2 b21) (neg2 b80) (neg2 b54) (neg2 b26) (neg2 b57) (neg2 b79) (neg2 b51) b75 (neg2 b4)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b50 : ¬ v 50 := u6x3 (d1221 v h) b1 b114 b97 b131 (neg2 b77)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  exact u5x5 (d2593 v h) (neg2 b94) (neg2 b6) (neg2 b5) (neg2 b49) (neg2 b51)

theorem d2658 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 92 ∨ ¬ v 79 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b74 : ¬ v 74 := u5x0 (d1687 v h) (neg2 b14) (neg2 b4) (neg2 b53) (neg2 b51)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b3 : ¬ v 3 := u4x0 h.g0.c106 (neg2 b4) (neg2 b13) (neg2 b14)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  have b50 : ¬ v 50 := u6x3 (d1221 v h) b1 b114 b97 b131 (neg2 b77)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  have b2 : ¬ v 2 := u4x0 h.g0.c22 (neg2 b7) (neg2 b14) (neg2 b16)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  exact u3x3 h.g3.c459 (neg2 b85) (neg2 b49) b2

theorem d2659 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 54 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  exact u4x4 (d2469 v h) b13 b76 (neg2 b79) (neg2 b54)

theorem d2660 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 19 ∨ v 92 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u4x1 (d2534 v h) b19 (neg2 b55) b75
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b80 : ¬ v 80 := u5x1 (d2467 v h) b19 b131 b114 b97
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : ¬ v 91 := u5x0 (d2122 v h) (neg2 b4) (neg2 b51) (neg2 b49) (neg2 b2)
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d2661 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 92 ∨ ¬ v 4 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b55 : ¬ v 55 := u7x0 (d2660 v h) b19 b92 (neg2 b85) (neg2 b51) b75 (neg2 b4)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b98 : ¬ v 98 := u3x0 h.g4.c570 (neg2 b56) b19
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b115 : ¬ v 115 := u3x0 h.g5.c695 (neg2 b56) b19
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : ¬ v 49 := u8x6 (d1473 v h) b1 b116 b99 b133 b132 b115 b98
  exact u2x2 h.g2.c433 (neg2 b74) b49

theorem d2662 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 23 ∨ v 94 ∨ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b80 : ¬ v 80 := u4x3 (d1780 v h) b23 b94 (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2663 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 90 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b75 : ¬ v 75 := u3x0 (d2655 v h) b88 b86
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b94 : ¬ v 94 := u7x0 (d2657 v h) b92 (neg2 b90) (neg2 b85) (neg2 b51) b88 b86
  have b53 : ¬ v 53 := u7x0 (d2658 v h) b92 (neg2 b79) (neg2 b85) (neg2 b51) b75 (neg2 b4)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b17 : v 17 := u4x0 (d2629 v h) (neg2 b54) b94 (neg2 b79)
  have b13 : v 13 := u3x0 (d2659 v h) (neg2 b54) (neg2 b79)
  have b19 : v 19 := u6x0 (d2661 v h) b92 (neg2 b4) (neg2 b85) (neg2 b51) b75
  have b23 : ¬ v 23 := u4x3 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b19)
  have b55 : v 55 := u4x0 (d2662 v h) b23 b94 b92
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b15 : v 15 := u6x0 (d2630 v h) (neg2 b55) (neg2 b54) (neg2 b85) (neg2 b79) (neg2 b4)
  have b3 : ¬ v 3 := u4x0 h.g0.c121 (neg2 b4) (neg2 b19) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g1.c197 (neg2 b13) (neg2 b15) (neg2 b19)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b80 : ¬ v 80 := u3x1 h.g3.c502 (neg2 b90) b21
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b50 : ¬ v 50 := u6x3 (d1221 v h) b1 b114 b97 b131 (neg2 b77)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  exact u5x5 (d2122 v h) (neg2 b91) (neg2 b4) (neg2 b51) (neg2 b49) (neg2 b2)

theorem d2664 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 15 ∨ ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  exact u6x6 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138 b104

theorem d2665 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 138 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 76 ∨ v 94 ∨ ¬ v 13 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b81 : ¬ v 81 := u3x1 h.g3.c453 (neg2 b76) b25
  have b58 : ¬ v 58 := u3x1 h.g6.c871 (neg2 b138) b27
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2666 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 5 ∨ ¬ v 76 ∨ v 3 ∨ v 94 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 85 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b50 : ¬ v 50 := u6x3 (d1221 v h) b1 b114 b97 b131 (neg2 b77)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b26 : ¬ v 26 := u8x0 (d2665 v h) (neg2 b138) (neg2 b2) (neg2 b5) (neg2 b76) b94 (neg2 b13) (neg2 b14)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b27 : v 27 := u3x2 h.g6.c871 (neg2 b138) (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b27)
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  exact u7x7 (d1158 v h) b3 (neg2 b51) b98 b115 b1 b132 (neg2 b77)

theorem d2667 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 2 ∨ ¬ v 77 ∨ ¬ v 14 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b9 : v 9 := u3x2 h.g4.c550 (neg2 b96) (neg2 b77)
  exact u4x4 h.g0.c23 (neg2 b2) (neg2 b9) (neg2 b14) (neg2 b17)

theorem d2668 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 92 ∨ ¬ v 90 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b94 : ¬ v 94 := u5x2 (d2625 v h) (neg2 b53) (neg2 b85) (neg2 b51) (neg2 b4)
  have b74 : ¬ v 74 := u5x0 (d1687 v h) (neg2 b14) (neg2 b4) (neg2 b53) (neg2 b51)
  have b3 : ¬ v 3 := u4x0 h.g0.c106 (neg2 b4) (neg2 b13) (neg2 b14)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b99 : ¬ v 99 := u3x0 h.g4.c575 (neg2 b77) b1
  have b116 : ¬ v 116 := u3x0 h.g5.c700 (neg2 b77) b1
  have b133 : ¬ v 133 := u3x0 h.g6.c825 (neg2 b77) b1
  have b50 : ¬ v 50 := u6x3 (d1221 v h) b1 b114 b97 b131 (neg2 b77)
  have b19 : v 19 := u8x0 (d2012 v h) b133 b99 b116 (neg2 b56) b97 b114 b131
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b21 : v 21 := u5x0 (d2664 v h) b15 (neg2 b53) (neg2 b56) (neg2 b79)
  have b138 : ¬ v 138 := u11x0 (d2666 v h) (neg2 b21) (neg2 b19) (neg2 b5) (neg2 b76) b3 b94 (neg2 b13) (neg2 b14) (neg2 b85) (neg2 b51)
  have b96 : ¬ v 96 := u5x0 (d2667 v h) (neg2 b2) (neg2 b77) (neg2 b14) (neg2 b79)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b115 : ¬ v 115 := u2x0 h.g5.c691 b62
  have b121 : ¬ v 121 := u2x0 h.g5.c741 b62
  have b104 : v 104 := u6x5 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138
  have b27 : v 27 := u3x2 h.g5.c621 (neg2 b104) (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b27)
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  exact u7x7 (d1158 v h) b3 (neg2 b51) b98 b115 b1 b132 (neg2 b77)

theorem d2669 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 115 ∨ v 132 ∨ v 98 ∨ ¬ v 57 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b74 : ¬ v 74 := u3x0 h.g2.c437 (neg2 b57) b25
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : ¬ v 77 := u8x7 (d1136 v h) b1 b131 b114 b97 b98 b115 b132
  exact u2x2 h.g3.c449 (neg2 b76) b77

theorem d2670 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 56 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b98 : ¬ v 98 := u3x0 h.g4.c570 (neg2 b56) b19
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b115 : ¬ v 115 := u3x0 h.g5.c695 (neg2 b56) b19
  have b25 : v 25 := u6x0 (d2669 v h) b115 b132 b98 (neg2 b57) b75
  have b3 : ¬ v 3 := u4x0 h.g0.c136 (neg2 b4) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b77 : ¬ v 77 := u7x6 (d1158 v h) b3 (neg2 b51) b98 b115 b1 b132
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  exact u2x2 h.g3.c449 (neg2 b76) b77

theorem d2671 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 10 ∨ ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d2672 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b49 : ¬ v 49 := u5x0 (d2671 v h) (neg2 b10) (neg2 b94) (neg2 b85) (neg2 b4)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b25 : v 25 := u6x0 (d2669 v h) b115 b132 b98 (neg2 b57) b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b3 : ¬ v 3 := u4x0 h.g0.c136 (neg2 b4) (neg2 b25) (neg2 b26)
  exact u7x7 (d1158 v h) b3 (neg2 b51) b98 b115 b1 b132 (neg2 b77)

theorem d2673 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 92 ∨ ¬ v 85 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : ¬ v 26 := u4x3 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g1.c213 (neg2 b13) (neg2 b16) (neg2 b25)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : ¬ v 58 := u3x1 h.g3.c520 (neg2 b92) b28
  exact u2x2 h.g2.c425 b57 b58

theorem d2674 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 92 ∨ v 94 ∨ ¬ v 85 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u3x0 (d2542 v h) (neg2 b74) b25
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g1.c166 (neg2 b3) (neg2 b4) (neg2 b37) (neg2 b38)

theorem d2675 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 74 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 54 ∨ ¬ v 92 ∨ v 94 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b98 : ¬ v 98 := u3x0 h.g4.c570 (neg2 b56) b19
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b115 : ¬ v 115 := u3x0 h.g5.c695 (neg2 b56) b19
  have b57 : ¬ v 57 := u6x4 (d2669 v h) b25 b115 b132 b98 b75
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b81 : ¬ v 81 := u4x2 (d1409 v h) b25 (neg2 b58) b74
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b49 : ¬ v 49 := u6x4 (d1694 v h) b19 b1 (neg2 b77) b132 (neg2 b56)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b9 : ¬ v 9 := u5x3 (d1138 v h) (neg2 b92) (neg2 b17) (neg2 b50) (neg2 b54)
  exact u3x3 h.g4.c542 (neg2 b95) (neg2 b50) b9

theorem d2676 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 13 ∨ ¬ v 54 ∨ ¬ v 92 ∨ v 94 ∨ ¬ v 85 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b25 : ¬ v 25 := u7x0 (d2673 v h) (neg2 b3) (neg2 b13) (neg2 b16) (neg2 b92) (neg2 b85) (neg2 b4)
  have b74 : ¬ v 74 := u7x0 (d2674 v h) b25 (neg2 b3) (neg2 b92) b94 (neg2 b85) (neg2 b4)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b19 : v 19 := u8x0 (d2675 v h) b74 b25 (neg2 b17) (neg2 b54) (neg2 b92) b94 b75
  have b81 : ¬ v 81 := u3x1 h.g3.c453 (neg2 b76) b25
  have b23 : ¬ v 23 := u4x3 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b19)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : ¬ v 95 := u3x0 h.g4.c545 (neg2 b56) b23
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2677 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b75 : ¬ v 75 := u3x0 (d2655 v h) b88 b86
  have b94 : ¬ v 94 := u5x0 (d2672 v h) (neg2 b85) (neg2 b51) b75 (neg2 b4)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b92 : v 92 := u6x0 (d2663 v h) (neg2 b90) (neg2 b85) (neg2 b51) b88 b86
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b53 : ¬ v 53 := u7x0 (d2668 v h) (neg2 b92) (neg2 b90) (neg2 b85) (neg2 b51) b75 (neg2 b4)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x0 (d2659 v h) (neg2 b54) (neg2 b79)
  have b17 : v 17 := u4x0 (d2629 v h) (neg2 b54) b94 (neg2 b79)
  have b3 : ¬ v 3 := u9x0 (d2676 v h) (neg2 b17) (neg2 b13) (neg2 b54) (neg2 b92) b94 (neg2 b85) b75 (neg2 b4)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b99 : ¬ v 99 := u3x0 h.g4.c575 (neg2 b77) b1
  have b116 : ¬ v 116 := u3x0 h.g5.c700 (neg2 b77) b1
  have b133 : ¬ v 133 := u3x0 h.g6.c825 (neg2 b77) b1
  have b50 : ¬ v 50 := u6x3 (d1221 v h) b1 b114 b97 b131 (neg2 b77)
  have b19 : v 19 := u8x0 (d2012 v h) b133 b99 b116 (neg2 b56) b97 b114 b131
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b23 : ¬ v 23 := u4x3 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b19)
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b95 : ¬ v 95 := u3x0 h.g4.c545 (neg2 b56) b23
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b9 : ¬ v 9 := u8x6 (d1562 v h) (neg2 b79) (neg2 b54) b103 b120 b137 (neg2 b5) (neg2 b96)
  exact u3x3 h.g4.c550 (neg2 b96) (neg2 b77) b9

theorem d2679 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 13 ∨ ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 54 ∨ v 94 ∨ v 75 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u4x3 (d2462 v h) b13 (neg2 b77) (neg2 b54)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b5 : v 5 := u4x3 (d2032 v h) b49 b88 b75
  have b9 : ¬ v 9 := u4x1 h.g0.c41 (neg2 b5) (neg2 b21) (neg2 b23)
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  have b96 : ¬ v 96 := u3x0 h.g4.c550 (neg2 b77) b9
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2680 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 89 ∨ ¬ v 85 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u4x3 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b26 : ¬ v 26 := u4x3 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  exact u2x2 h.g2.c425 b57 b58

theorem d2681 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 25 ∨ ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 89 ∨ v 90 ∨ v 94 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  have b64 : v 64 := u5x3 (d1675 v h) (neg2 b85) b90 b1 (neg2 b74)
  have b81 : ¬ v 81 := u3x0 (d2542 v h) (neg2 b74) b25
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b47 : ¬ v 47 := u4x3 h.g2.c326 (neg2 b21) (neg2 b23) (neg2 b45)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  exact u3x3 h.g4.c548 (neg2 b95) (neg2 b64) b47

theorem d2682 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 19 ∨ v 92 ∨ v 90 ∨ v 94 ∨ ¬ v 85 ∨ v 75 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b20 : ¬ v 20 := u4x3 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b23 : v 23 := u4x1 (d2662 v h) b55 b94 b92
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b25 : ¬ v 25 := u6x0 (d2680 v h) (neg2 b3) (neg2 b19) (neg2 b89) (neg2 b85) (neg2 b4)
  have b74 : ¬ v 74 := u8x0 (d2681 v h) b25 (neg2 b21) (neg2 b23) (neg2 b89) b90 b94 (neg2 b85)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b81 : ¬ v 81 := u3x1 h.g3.c453 (neg2 b76) b25
  have b13 : v 13 := u8x1 (d2679 v h) (neg2 b77) (neg2 b21) (neg2 b23) (neg2 b54) b94 b75 b88
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b17 : ¬ v 17 := u4x1 h.g1.c199 (neg2 b13) (neg2 b19) (neg2 b23)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  exact u3x3 h.g4.c544 (neg2 b95) (neg2 b54) b17

theorem d2683 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 115 ∨ ¬ v 77 ∨ ¬ v 49 ∨ v 98 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u6x6 (d1154 v h) b1 (neg2 b49) b98 b115 b132 (neg2 b77)

theorem d2686 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u3x3 h.g4.c567 (neg2 b98) (neg2 b50) b1

theorem d2687 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u3x3 h.g5.c692 (neg2 b115) (neg2 b50) b1

theorem d2688 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u3x3 h.g6.c817 (neg2 b132) (neg2 b50) b1

theorem d2689 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u3x3 h.g4.c575 (neg2 b99) (neg2 b77) b1

theorem d2690 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u3x3 h.g5.c700 (neg2 b116) (neg2 b77) b1

theorem d2694 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 49 ∨ ¬ v 4 ∨ v 98 ∨ ¬ v 56 ∨ ¬ v 77 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u8x8 (d1587 v h) b1 b98 (neg2 b4) (neg2 b77) (neg2 b49) (neg2 b20) (neg2 b56) (neg2 b52)

theorem d2695 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b133 : v 133 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u3x3 h.g6.c825 (neg2 b133) (neg2 b77) b1

theorem d2696 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 52 ∨ v 3 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u5x5 (d1230 v h) b3 b1 (neg2 b52) (neg2 b49) (neg2 b77)

theorem d2697 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 132 ∨ ¬ v 77 ∨ ¬ v 56 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u6x6 (d1694 v h) b19 b1 (neg2 b77) b132 (neg2 b49) (neg2 b56)

theorem d2699 (v : Nat → Prop) (h : Inputs v) : v 104 ∨ v 121 ∨ v 138 ∨ ¬ v 21 ∨ v 116 ∨ ¬ v 50 ∨ ¬ v 79 ∨ ¬ v 19 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : ¬ v 104 := fun z => rejected (Or.inl z)
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u10x10 (d1534 v h) (neg2 b53) b121 b1 (neg2 b50) b116 b104 b138 (neg2 b21) (neg2 b79) (neg2 b19)

theorem d2701 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 52 ∨ ¬ v 78 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u5x5 (d1636 v h) b3 b1 (neg2 b78) (neg2 b49) (neg2 b52)

theorem d2705 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 115 ∨ v 3 ∨ ¬ v 77 ∨ ¬ v 51 ∨ v 98 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u7x7 (d1158 v h) b3 (neg2 b51) b98 b115 b1 b132 (neg2 b77)

theorem d2707 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 13 ∨ v 132 ∨ v 97 ∨ ¬ v 77 ∨ v 98 ∨ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u8x8 (d1322 v h) b13 b97 (neg2 b77) (neg2 b53) b98 b132 b115 b1

theorem d2713 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 77 ∨ v 131 ∨ v 114 ∨ v 97 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u6x6 (d1221 v h) b1 b114 b97 (neg2 b50) b131 (neg2 b77)

theorem d2714 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 116 ∨ v 114 ∨ v 131 ∨ v 99 ∨ v 133 ∨ v 97 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u8x8 (d1417 v h) b1 b99 b133 b131 b116 (neg2 b50) b97 b114

theorem d2715 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b131 : v 131 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u3x3 h.g6.c809 (neg2 b131) (neg2 b49) b1

theorem d2717 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 115 ∨ v 133 ∨ v 116 ∨ ¬ v 49 ∨ v 98 ∨ v 99 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u8x8 (d1473 v h) b1 b116 b99 b133 b132 b115 (neg2 b49) b98

theorem d2724 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u3x3 h.g5.c684 (neg2 b114) (neg2 b49) b1

theorem d2725 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u3x3 h.g4.c559 (neg2 b97) (neg2 b49) b1

theorem d2727 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 74 ∨ ¬ v 13 ∨ v 97 ∨ ¬ v 14 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b119 : v 119 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u7x7 (d1300 v h) (neg2 b80) b1 (neg2 b119) b97 (neg2 b14) (neg2 b13) (neg2 b74)

theorem d2730 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 58 ∨ v 25 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u5x5 (d1590 v h) b25 b1 (neg2 b81) (neg2 b58) (neg2 b49)

theorem d2738 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 74 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d2432 v h) 
  exact u4x4 (d1883 v h) b19 b1 (neg2 b74) (neg2 b77)

theorem d2740 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 76 ∨ v 3 ∨ v 94 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b81 : ¬ v 81 := u3x1 h.g3.c453 (neg2 b76) b25
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  exact u6x6 (d2705 v h) b132 b115 b3 (neg2 b77) (neg2 b51) b98

theorem d2741 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 25 ∨ ¬ v 80 ∨ ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 89 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b26 : ¬ v 26 := u4x3 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b21 : ¬ v 21 := u4x1 h.g1.c272 (neg2 b19) (neg2 b25) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g1.c212 (neg2 b13) (neg2 b25) (neg2 b27)
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d2742 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 90 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b94 : ¬ v 94 := u5x0 (d2672 v h) (neg2 b85) (neg2 b51) b75 (neg2 b4)
  have b19 : v 19 := u6x0 (d2661 v h) b92 (neg2 b4) (neg2 b85) (neg2 b51) b75
  have b3 : ¬ v 3 := u9x0 (d2682 v h) (neg2 b19) b92 b90 b94 (neg2 b85) b75 (neg2 b4) b88
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b50 : ¬ v 50 := u5x0 (d2713 v h) (neg2 b77) b131 b114 b97
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  have b91 : ¬ v 91 := u5x0 (d2122 v h) (neg2 b4) (neg2 b51) (neg2 b49) (neg2 b2)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b25 : v 25 := u5x0 (d2740 v h) (neg2 b76) b3 b94 (neg2 b51)
  have b55 : ¬ v 55 := u7x0 (d2741 v h) (neg2 b25) (neg2 b80) (neg2 b13) (neg2 b19) (neg2 b89) (neg2 b85)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b23 : v 23 := u4x1 (d2662 v h) b55 b94 b92
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b17 : ¬ v 17 := u4x1 h.g1.c199 (neg2 b13) (neg2 b19) (neg2 b23)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b95 : ¬ v 95 := u3x0 h.g4.c544 (neg2 b54) b17
  have b81 : ¬ v 81 := u5x3 (d1648 v h) b27 b15 (neg2 b89) (neg2 b54)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2743 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 5 ∨ ¬ v 77 ∨ ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b49 : ¬ v 49 := u5x0 (d2697 v h) b132 (neg2 b77) (neg2 b56) b19
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b58 : ¬ v 58 := u5x0 (d1909 v h) (neg2 b92) (neg2 b89) (neg2 b7) (neg2 b5)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  exact u7x7 (d2670 v h) b19 (neg2 b26) (neg2 b57) (neg2 b56) (neg2 b51) b75 (neg2 b4)

theorem d2744 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 76 ∨ ¬ v 92 ∨ ¬ v 89 ∨ v 94 ∨ ¬ v 85 ∨ v 75 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b25 : ¬ v 25 := u6x0 (d2680 v h) (neg2 b3) (neg2 b19) (neg2 b89) (neg2 b85) (neg2 b4)
  have b81 : ¬ v 81 := u3x1 h.g3.c453 (neg2 b76) b25
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b13 : v 13 := u8x1 (d2679 v h) (neg2 b77) (neg2 b21) (neg2 b23) (neg2 b54) b94 b75 b88
  exact u9x9 (d2676 v h) (neg2 b3) (neg2 b17) (neg2 b13) (neg2 b54) (neg2 b92) b94 (neg2 b85) b75 (neg2 b4)

theorem d2745 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 51 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u3x0 (d2655 v h) b88 b86
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b94 : ¬ v 94 := u5x0 (d2672 v h) (neg2 b85) (neg2 b51) b75 (neg2 b4)
  have b90 : ¬ v 90 := u5x0 (d2677 v h) (neg2 b85) (neg2 b51) b88 b86
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b92 : v 92 := u7x0 (d2742 v h) b90 (neg2 b85) (neg2 b51) b75 (neg2 b4) b88
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b74 : ¬ v 74 := u5x0 (d2601 v h) (neg2 b89) b90 (neg2 b85) (neg2 b92)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u5x0 (d2597 v h) (neg2 b77) b75 (neg2 b92) b88
  have b19 : v 19 := u9x0 (d2743 v h) (neg2 b5) (neg2 b77) (neg2 b92) (neg2 b89) (neg2 b85) (neg2 b51) b75 (neg2 b4)
  have b3 : ¬ v 3 := u10x0 (d2744 v h) (neg2 b19) (neg2 b76) (neg2 b92) (neg2 b89) b94 (neg2 b85) b75 (neg2 b4) b88
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b25 : v 25 := u5x0 (d2740 v h) (neg2 b76) b3 b94 (neg2 b51)
  have b50 : ¬ v 50 := u5x0 (d2713 v h) (neg2 b77) b131 b114 b97
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : ¬ v 81 := u5x3 (d1648 v h) b27 b15 (neg2 b89) (neg2 b54)
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2746 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 87 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b76 : ¬ v 76 := u5x0 (d1685 v h) (neg2 b79) (neg2 b14) (neg2 b4) (neg2 b78)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u4x0 (d2479 v h) b76 (neg2 b79) b75
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d2747 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 78 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  exact u4x4 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19) (neg2 b20)

theorem d2748 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 87 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b76 : ¬ v 76 := u5x0 (d2747 v h) (neg2 b20) (neg2 b80) (neg2 b78) (neg2 b4)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b19 : ¬ v 19 := u4x2 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b20)
  exact u5x5 (d2467 v h) b19 (neg2 b80) b131 b114 b97

theorem d2749 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 94 ∨ ¬ v 91 ∨ ¬ v 87 ∨ ¬ v 51 ∨ v 75 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : ¬ v 79 := u5x0 (d2746 v h) (neg2 b87) (neg2 b51) b75 (neg2 b4)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b2 : v 2 := u3x2 h.g3.c475 (neg2 b87) (neg2 b77)
  have b49 : ¬ v 49 := u5x3 (d2122 v h) (neg2 b91) (neg2 b4) (neg2 b51) (neg2 b2)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b5 : v 5 := u4x3 (d2032 v h) b49 b88 b75
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b139 : ¬ v 139 := u3x0 h.g6.c876 (neg2 b78) b6
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  have b15 : v 15 := u8x0 (d1123 v h) b139 b122 b120 b105 b103 b137 (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d2305 v h) (neg2 b15) (neg2 b54) (neg2 b50) (neg2 b5)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b9 : v 9 := u3x2 h.g4.c550 (neg2 b96) (neg2 b77)
  have b10 : v 10 := u3x2 h.g4.c551 (neg2 b96) (neg2 b78)
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d2753 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 74 ∨ ¬ v 89 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b37 : ¬ v 37 := u4x2 h.g1.c166 (neg2 b3) (neg2 b4) (neg2 b38)
  have b39 : ¬ v 39 := u4x3 h.g1.c171 (neg2 b4) (neg2 b6) (neg2 b38)
  have b61 : ¬ v 61 := u3x1 h.g2.c439 (neg2 b74) b37
  have b62 : ¬ v 62 := u3x1 h.g3.c497 (neg2 b89) b39
  exact u2x2 h.g2.c427 b61 b62

theorem d2754 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 13 ∨ ¬ v 33 ∨ ¬ v 3 ∨ ¬ v 74 ∨ ¬ v 89 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b98 : ¬ v 98 := u3x0 h.g4.c569 (neg2 b54) b13
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b115 : ¬ v 115 := u3x0 h.g5.c694 (neg2 b54) b13
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b32 : ¬ v 32 := u4x2 h.g1.c156 (neg2 b4) (neg2 b6) (neg2 b33)
  have b82 : ¬ v 82 := u3x1 h.g3.c479 (neg2 b87) b32
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b38 : ¬ v 38 := u6x0 (d2753 v h) (neg2 b6) (neg2 b3) (neg2 b74) (neg2 b89) (neg2 b4)
  have b83 : ¬ v 83 := u3x1 h.g3.c480 (neg2 b87) b38
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b133 : v 133 := u7x2 (d2717 v h) b132 b115 b116 (neg2 b49) b98 b99
  have b84 : v 84 := u2x1 h.g6.c824 (neg2 b133)
  have b44 : v 44 := u3x2 h.g3.c481 (neg2 b87) (neg2 b84)
  have b43 : ¬ v 43 := u4x2 h.g1.c181 (neg2 b3) (neg2 b4) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c186 (neg2 b4) (neg2 b6) (neg2 b44)
  have b63 : ¬ v 63 := u3x1 h.g2.c440 (neg2 b74) b43
  have b64 : ¬ v 64 := u4x2 (d991 v h) b45 b88 (neg2 b84)
  exact u2x2 h.g2.c428 b63 b64

theorem d2755 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 120 ∨ v 137 ∨ v 6 ∨ v 103 ∨ ¬ v 54 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u8x8 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b6 b137

theorem d2756 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 3 ∨ ¬ v 74 ∨ ¬ v 87 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  have b25 : v 25 := u3x2 (d2542 v h) (neg2 b81) (neg2 b74)
  exact u4x4 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b25) (neg2 b26)

theorem d2757 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 104 ∨ v 138 ∨ v 121 ∨ v 103 ∨ ¬ v 78 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  exact u8x8 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b6 b137

theorem d2758 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 51 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b75 : ¬ v 75 := u3x0 (d2655 v h) b88 b86
  have b85 : ¬ v 85 := u4x0 (d2745 v h) (neg2 b51) b88 b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b79 : ¬ v 79 := u5x0 (d2746 v h) (neg2 b87) (neg2 b51) b75 (neg2 b4)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b94 : ¬ v 94 := u5x0 (d2533 v h) (neg2 b91) (neg2 b51) b75 b86
  have b77 : ¬ v 77 := u8x0 (d2749 v h) b94 (neg2 b91) (neg2 b87) (neg2 b51) b75 (neg2 b4) b88
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b59 : ¬ v 59 := u4x1 (d1006 v h) (neg2 b51) (neg2 b91) (neg2 b74)
  have b57 : ¬ v 57 := u5x0 (d2473 v h) (neg2 b3) (neg2 b74) (neg2 b8) (neg2 b91)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b81 : ¬ v 81 := u5x0 (d2756 v h) (neg2 b3) (neg2 b74) (neg2 b87) (neg2 b4)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  have b15 : ¬ v 15 := u4x0 h.g1.c236 (neg2 b17) (neg2 b33) (neg2 b35)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b6 : v 6 := u7x0 (d2757 v h) b104 b138 b121 b103 (neg2 b78) (neg2 b51)
  have b25 : ¬ v 25 := u4x2 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b27)
  have b32 : ¬ v 32 := u4x2 h.g1.c156 (neg2 b4) (neg2 b6) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d2753 v h) (neg2 b6) (neg2 b3) (neg2 b74) (neg2 b89) (neg2 b4)
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  have b82 : ¬ v 82 := u3x1 h.g3.c479 (neg2 b87) b32
  have b83 : ¬ v 83 := u3x1 h.g3.c480 (neg2 b87) b38
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b133 : v 133 := u7x2 (d2717 v h) b132 b115 b116 (neg2 b49) b98 b99
  have b84 : v 84 := u2x1 h.g6.c824 (neg2 b133)
  have b44 : v 44 := u3x2 h.g3.c481 (neg2 b87) (neg2 b84)
  have b43 : ¬ v 43 := u4x2 h.g1.c181 (neg2 b3) (neg2 b4) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c186 (neg2 b4) (neg2 b6) (neg2 b44)
  have b63 : ¬ v 63 := u3x1 h.g2.c440 (neg2 b74) b43
  have b64 : ¬ v 64 := u4x2 (d991 v h) b45 b88 (neg2 b84)
  exact u2x2 h.g2.c428 b63 b64

theorem d2759 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b15 : v 15 := u7x0 (d2755 v h) b120 b137 b6 b103 (neg2 b54) (neg2 b78)
  have b60 : ¬ v 60 := u4x0 (d1953 v h) (neg2 b15) (neg2 b92) (neg2 b89)
  have b64 : ¬ v 64 := u4x0 (d2264 v h) (neg2 b15) (neg2 b89) (neg2 b92)
  have b62 : ¬ v 62 := u4x0 (d1954 v h) (neg2 b15) (neg2 b92) (neg2 b89)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b121 : ¬ v 121 := u2x0 h.g5.c741 b62
  exact u7x7 (d2757 v h) b6 b104 b138 b121 b103 (neg2 b78) (neg2 b51)

theorem d2760 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 6 ∨ ¬ v 92 ∨ ¬ v 87 ∨ v 75 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u5x0 (d2597 v h) (neg2 b77) b75 (neg2 b92) b88
  have b2 : v 2 := u3x2 h.g3.c475 (neg2 b87) (neg2 b77)
  exact u4x4 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4) (neg2 b6)

theorem d2761 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 10 ∨ ¬ v 94 ∨ ¬ v 3 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g1.c154 (neg2 b3) (neg2 b10) (neg2 b31) (neg2 b35)

theorem d2762 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 74 ∨ ¬ v 92 ∨ ¬ v 89 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b61 : ¬ v 61 := u4x1 (d1726 v h) (neg2 b51) (neg2 b94) (neg2 b74)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b39 : v 39 := u3x2 h.g3.c497 (neg2 b89) (neg2 b62)
  have b59 : ¬ v 59 := u5x0 (d2761 v h) (neg2 b10) (neg2 b94) (neg2 b3) (neg2 b74)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  exact u4x4 h.g2.c385 (neg2 b33) (neg2 b34) (neg2 b39) (neg2 b40)

theorem d2763 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : ¬ v 75 := u3x0 (d2655 v h) b88 b86
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b85 : ¬ v 85 := u4x0 (d2745 v h) (neg2 b51) b88 b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b79 : ¬ v 79 := u5x0 (d2746 v h) (neg2 b87) (neg2 b51) b75 (neg2 b4)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b80 : ¬ v 80 := u5x0 (d2748 v h) (neg2 b87) (neg2 b51) b75 (neg2 b4)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : ¬ v 91 := u4x0 (d2758 v h) (neg2 b51) b88 b86
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b6 : v 6 := u5x0 (d2759 v h) (neg2 b92) (neg2 b89) (neg2 b78) (neg2 b51)
  have b77 : ¬ v 77 := u7x0 (d2760 v h) (neg2 b6) (neg2 b92) (neg2 b87) b75 (neg2 b4) b88
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b81 : ¬ v 81 := u5x0 (d2756 v h) (neg2 b3) (neg2 b74) (neg2 b87) (neg2 b4)
  have b19 : ¬ v 19 := u4x2 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b21)
  have b38 : ¬ v 38 := u6x0 (d2753 v h) (neg2 b6) (neg2 b3) (neg2 b74) (neg2 b89) (neg2 b4)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b98 : ¬ v 98 := u3x0 h.g4.c570 (neg2 b56) b19
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b115 : ¬ v 115 := u3x0 h.g5.c695 (neg2 b56) b19
  have b83 : ¬ v 83 := u3x1 h.g3.c480 (neg2 b87) b38
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b94 : ¬ v 94 := u5x0 (d2762 v h) (neg2 b74) (neg2 b92) (neg2 b89) (neg2 b51)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b64 : ¬ v 64 := u4x0 (d2266 v h) (neg2 b58) (neg2 b89) (neg2 b92)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b44 : ¬ v 44 := u4x3 h.g1.c181 (neg2 b3) (neg2 b4) (neg2 b43)
  have b84 : ¬ v 84 := u3x1 h.g3.c481 (neg2 b87) b44
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b99 : v 99 := u7x6 (d2717 v h) b132 b115 b133 b116 (neg2 b49) b98
  have b82 : v 82 := u2x1 h.g4.c574 (neg2 b99)
  have b32 : v 32 := u3x2 h.g3.c479 (neg2 b87) (neg2 b82)
  have b31 : ¬ v 31 := u4x2 h.g1.c151 (neg2 b3) (neg2 b4) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g1.c156 (neg2 b4) (neg2 b6) (neg2 b32)
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  have b60 : ¬ v 60 := u3x1 h.g3.c496 (neg2 b89) b33
  exact u2x2 h.g2.c426 b59 b60

theorem d2764 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 76 ∨ ¬ v 87 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  exact u5x5 (d1685 v h) (neg2 b76) (neg2 b79) (neg2 b14) (neg2 b4) (neg2 b78)

theorem d2765 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 87 ∨ ¬ v 52 ∨ v 75 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b2 : v 2 := u3x2 h.g3.c475 (neg2 b87) (neg2 b77)
  have b79 : ¬ v 79 := u4x0 (d2764 v h) (neg2 b76) (neg2 b87) (neg2 b4)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b5 : ¬ v 5 := u4x1 h.g0.c6 (neg2 b2) (neg2 b4) (neg2 b6)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  exact u6x6 (d2481 v h) (neg2 b77) (neg2 b54) (neg2 b6) (neg2 b3) (neg2 b49) b5

theorem d2766 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 3 ∨ v 76 ∨ ¬ v 87 ∨ v 75 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : v 14 := u3x2 h.g3.c476 (neg2 b87) (neg2 b79)
  have b13 : v 13 := u4x0 (d2479 v h) b76 (neg2 b79) b75
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d2767 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 91 ∨ ¬ v 94 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u5x5 (d2056 v h) (neg2 b91) (neg2 b35) (neg2 b59) (neg2 b9) (neg2 b49)

theorem d2768 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 74 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : v 44 := u3x2 h.g3.c481 (neg2 b87) (neg2 b84)
  have b43 : ¬ v 43 := u4x2 h.g1.c181 (neg2 b3) (neg2 b4) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c186 (neg2 b4) (neg2 b6) (neg2 b44)
  have b63 : ¬ v 63 := u3x1 h.g2.c440 (neg2 b74) b43
  have b64 : ¬ v 64 := u4x2 (d991 v h) b45 b88 (neg2 b84)
  exact u2x2 h.g2.c428 b63 b64

theorem d2769 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 103 ∨ v 137 ∨ v 120 ∨ ¬ v 6 ∨ ¬ v 89 ∨ ¬ v 3 ∨ ¬ v 74 ∨ ¬ v 87 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : ¬ v 84 := u7x0 (d2768 v h) (neg2 b6) (neg2 b3) (neg2 b74) (neg2 b87) (neg2 b4) b88
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b38 : ¬ v 38 := u6x0 (d2753 v h) (neg2 b6) (neg2 b3) (neg2 b74) (neg2 b89) (neg2 b4)
  have b83 : ¬ v 83 := u3x1 h.g3.c480 (neg2 b87) b38
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b32 : ¬ v 32 := u4x2 h.g1.c156 (neg2 b4) (neg2 b6) (neg2 b33)
  have b13 : v 13 := u9x1 (d2754 v h) (neg2 b6) (neg2 b33) (neg2 b3) (neg2 b74) (neg2 b89) (neg2 b87) (neg2 b4) b88
  have b82 : ¬ v 82 := u3x1 h.g3.c479 (neg2 b87) b32
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d2770 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 99 ∨ ¬ v 3 ∨ ¬ v 74 ∨ ¬ v 87 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : v 19 := u7x0 (d1020 v h) b97 b114 b99 (neg2 b80) (neg2 b74) b131
  exact u4x4 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19) (neg2 b20)

theorem d2771 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 89 ∨ ¬ v 74 ∨ ¬ v 87 ∨ ¬ v 52 ∨ ¬ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b3 : v 3 := u4x3 (d2701 v h) (neg2 b49) (neg2 b52) (neg2 b78)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b27 : ¬ v 27 := u6x1 (d2623 v h) (neg2 b74) (neg2 b57) (neg2 b6) (neg2 b78) (neg2 b52)
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b33 : ¬ v 33 := u11x0 (d2769 v h) b103 b137 b120 (neg2 b6) (neg2 b89) (neg2 b3) (neg2 b74) (neg2 b87) (neg2 b4) b88
  have b60 : ¬ v 60 := u3x1 h.g3.c496 (neg2 b89) b33
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b91 : ¬ v 91 := u4x1 (d2767 v h) (neg2 b59) (neg2 b94) (neg2 b49)
  have b32 : ¬ v 32 := u4x3 h.g1.c151 (neg2 b3) (neg2 b4) (neg2 b31)
  have b61 : ¬ v 61 := u5x0 (d1050 v h) (neg2 b31) (neg2 b74) (neg2 b35) (neg2 b94)
  have b8 : v 8 := u4x0 (d1624 v h) (neg2 b78) (neg2 b52) b91
  have b82 : ¬ v 82 := u3x1 h.g3.c479 (neg2 b87) b32
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b80 : ¬ v 80 := u6x0 (d2770 v h) b99 (neg2 b3) (neg2 b74) (neg2 b87) (neg2 b4)
  have b92 : ¬ v 92 := u5x4 (d2618 v h) (neg2 b62) (neg2 b6) (neg2 b89) (neg2 b8)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d2772 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr z)
  have b4 : v 4 := u3x0 (d2624 v h) b88 b86
  have b75 : ¬ v 75 := u3x0 (d2655 v h) b88 b86
  have b51 : ¬ v 51 := u3x0 (d2763 v h) b88 b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b76 : ¬ v 76 := u6x0 (d2765 v h) (neg2 b87) (neg2 b52) b75 (neg2 b4) b88
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b3 : v 3 := u4x3 (d2701 v h) (neg2 b49) (neg2 b52) (neg2 b78)
  have b81 : ¬ v 81 := u5x0 (d2756 v h) (neg2 b3) (neg2 b74) (neg2 b87) (neg2 b4)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b79 : ¬ v 79 := u6x0 (d2766 v h) (neg2 b3) b76 (neg2 b87) b75 (neg2 b4)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b94 : ¬ v 94 := u7x0 (d2771 v h) (neg2 b89) (neg2 b74) (neg2 b87) (neg2 b52) (neg2 b4) b88
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b91 : ¬ v 91 := u6x2 (d2486 v h) (neg2 b95) (neg2 b10) (neg2 b74) (neg2 b89) (neg2 b6)
  have b64 : ¬ v 64 := u5x0 (d2485 v h) (neg2 b95) (neg2 b10) (neg2 b89) (neg2 b6)
  have b15 : ¬ v 15 := u4x2 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b17)
  have b8 : v 8 := u4x0 (d1624 v h) (neg2 b78) (neg2 b52) b91
  have b138 : ¬ v 138 := u2x0 h.g6.c866 b64
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b92 : ¬ v 92 := u5x4 (d2181 v h) (neg2 b58) (neg2 b89) (neg2 b6) (neg2 b8)
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  exact u3x3 h.g3.c477 (neg2 b87) (neg2 b80) b20

theorem d2775 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b57 : ¬ v 57 := u5x1 (d2021 v h) (neg2 b91) (neg2 b51) (neg2 b88) (neg2 b6)
  have b94 : ¬ v 94 := u4x1 (d2089 v h) (neg2 b91) (neg2 b53) (neg2 b51)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b61 : ¬ v 61 := u4x0 (d1971 v h) (neg2 b91) (neg2 b53) (neg2 b85)
  have b15 : ¬ v 15 := u5x2 (d2015 v h) (neg2 b91) (neg2 b51) (neg2 b53) (neg2 b6)
  have b63 : ¬ v 63 := u5x0 (d1931 v h) (neg2 b16) (neg2 b91) (neg2 b85) (neg2 b14)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b27 : ¬ v 27 := u4x3 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b25)
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b81 : ¬ v 81 := u7x0 (d2375 v h) b27 b121 b104 b138 b15 (neg2 b53)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b41 : v 41 := u3x2 h.g4.c547 (neg2 b95) (neg2 b62)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g2.c409 (neg2 b37) (neg2 b41) (neg2 b43) (neg2 b47)

theorem d2776 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 95 ∨ ¬ v 23 ∨ ¬ v 19 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u4x4 h.g2.c289 (neg2 b19) (neg2 b23) (neg2 b31) (neg2 b35)

theorem d2777 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : ¬ v 91 := u6x0 (d2775 v h) (neg2 b3) (neg2 b85) (neg2 b51) (neg2 b75) (neg2 b88)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b21 : ¬ v 21 := u4x3 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b121 : ¬ v 121 := u3x1 (d2378 v h) b21 (neg2 b88)
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b94 : ¬ v 94 := u5x0 (d2047 v h) (neg2 b15) (neg2 b53) (neg2 b51) (neg2 b6)
  have b23 : v 23 := u4x1 (d2662 v h) b55 b94 b92
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25)
  have b95 : v 95 := u4x1 (d2458 v h) b26 (neg2 b85) b4
  have b60 : ¬ v 60 := u5x0 (d2776 v h) (neg2 b95) (neg2 b23) (neg2 b19) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  exact u4x4 h.g1.c231 (neg2 b14) (neg2 b15) (neg2 b32) (neg2 b33)

theorem d2778 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 28 ∨ ¬ v 25 ∨ ¬ v 92 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  exact u4x4 h.g2.c333 (neg2 b25) (neg2 b28) (neg2 b31) (neg2 b34)

theorem d2779 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 92 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b94 : ¬ v 94 := u6x0 (d2569 v h) (neg2 b53) (neg2 b85) (neg2 b14) (neg2 b75) (neg2 b92)
  have b13 : ¬ v 13 := u4x2 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b15)
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b27 : ¬ v 27 := u4x3 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b25)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b60 : ¬ v 60 := u5x0 (d2778 v h) (neg2 b28) (neg2 b25) (neg2 b92) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  exact u4x4 h.g1.c231 (neg2 b14) (neg2 b15) (neg2 b32) (neg2 b33)

theorem d2780 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 92 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b94 : ¬ v 94 := u6x0 (d2569 v h) (neg2 b53) (neg2 b85) (neg2 b14) (neg2 b75) (neg2 b92)
  have b13 : ¬ v 13 := u7x3 (d2572 v h) (neg2 b60) b94 (neg2 b85) (neg2 b14) (neg2 b75) (neg2 b92)
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b27 : ¬ v 27 := u4x3 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b25)
  have b28 : ¬ v 28 := u5x1 (d2778 v h) (neg2 b60) (neg2 b25) (neg2 b92) (neg2 b75)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b58 : ¬ v 58 := u3x1 h.g3.c520 (neg2 b92) b28
  exact u2x2 h.g2.c425 b57 b58

theorem d2781 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b92 : v 92 := u7x0 (d2777 v h) (neg2 b3) (neg2 b85) b4 (neg2 b51) (neg2 b75) (neg2 b88)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b94 : ¬ v 94 := u6x0 (d2569 v h) (neg2 b53) (neg2 b85) (neg2 b14) (neg2 b75) (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b21 : ¬ v 21 := u4x3 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19)
  have b121 : ¬ v 121 := u3x1 (d2378 v h) b21 (neg2 b88)
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b15 : ¬ v 15 := u7x0 (d2779 v h) (neg2 b92) (neg2 b3) (neg2 b85) (neg2 b6) (neg2 b75) (neg2 b88)
  have b60 : ¬ v 60 := u7x0 (d2780 v h) (neg2 b92) (neg2 b3) (neg2 b85) (neg2 b6) (neg2 b75) (neg2 b88)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b31 : ¬ v 31 := u4x2 h.g1.c152 (neg2 b3) (neg2 b6) (neg2 b33)
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b27 : ¬ v 27 := u4x3 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b25)
  have b81 : ¬ v 81 := u7x0 (d2375 v h) b27 b121 b104 b138 b15 (neg2 b53)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u4x4 h.g2.c381 (neg2 b32) (neg2 b33) (neg2 b38) (neg2 b39)

theorem d2782 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 92 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 51 ∨ ¬ v 50 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b15 : ¬ v 15 := u5x1 (d2047 v h) (neg2 b94) (neg2 b53) (neg2 b51) (neg2 b6)
  have b91 : ¬ v 91 := u4x0 (d2089 v h) (neg2 b94) (neg2 b53) (neg2 b51)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b2 : ¬ v 2 := u7x2 (d1489 v h) (neg2 b27) (neg2 b26) (neg2 b20) (neg2 b80) b103 b15
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b135 : ¬ v 135 := u3x0 h.g6.c842 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  exact u11x11 (d2374 v h) (neg2 b94) (neg2 b85) b101 b135 b118 b15 (neg2 b14) b4 b92 b86 (neg2 b88)

theorem d2783 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 94 ∨ v 92 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u6x0 (d2781 v h) (neg2 b85) b4 (neg2 b51) (neg2 b75) (neg2 b88)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b91 : ¬ v 91 := u5x0 (d2015 v h) (neg2 b51) (neg2 b15) (neg2 b53) (neg2 b6)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b26 : ¬ v 26 := u4x3 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b95 : v 95 := u4x1 (d2458 v h) b26 (neg2 b85) b4
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b23 : v 23 := u4x1 (d2662 v h) b55 b94 b92
  have b60 : ¬ v 60 := u5x0 (d2776 v h) (neg2 b95) (neg2 b23) (neg2 b19) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  exact u4x4 h.g1.c231 (neg2 b14) (neg2 b15) (neg2 b32) (neg2 b33)

theorem d2784 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 15 ∨ v 94 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  exact u7x7 (d2375 v h) (neg2 b81) b27 b121 b104 b138 b15 (neg2 b53)

theorem d2785 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 60 ∨ v 15 ∨ v 94 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b57 : ¬ v 57 := u5x1 (d2021 v h) (neg2 b91) (neg2 b51) (neg2 b88) (neg2 b6)
  have b61 : ¬ v 61 := u4x0 (d1971 v h) (neg2 b91) (neg2 b53) (neg2 b85)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b95 : v 95 := u9x0 (d2784 v h) (neg2 b58) (neg2 b20) (neg2 b21) b15 b94 (neg2 b85) b4 (neg2 b53)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  have b41 : v 41 := u3x2 h.g4.c547 (neg2 b95) (neg2 b62)
  exact u4x4 h.g2.c379 (neg2 b31) (neg2 b35) (neg2 b37) (neg2 b41)

theorem d2786 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 94 ∨ v 92 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u8x0 (d2783 v h) b94 b92 (neg2 b85) b4 (neg2 b51) (neg2 b75) (neg2 b88)
  have b3 : ¬ v 3 := u6x0 (d2781 v h) (neg2 b85) b4 (neg2 b51) (neg2 b75) (neg2 b88)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b91 : ¬ v 91 := u9x0 (d2785 v h) (neg2 b60) b15 b94 (neg2 b85) b4 (neg2 b51) (neg2 b75) (neg2 b88)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b26 : ¬ v 26 := u4x3 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25)
  have b95 : v 95 := u4x1 (d2458 v h) b26 (neg2 b85) b4
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  have b23 : ¬ v 23 := u5x2 (d2776 v h) (neg2 b60) (neg2 b95) (neg2 b19) (neg2 b75)
  have b55 : v 55 := u4x0 (d2662 v h) b23 b94 b92
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b63 : ¬ v 63 := u5x0 (d2368 v h) (neg2 b21) (neg2 b20) (neg2 b85) (neg2 b88)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g2.c394 (neg2 b31) (neg2 b35) (neg2 b43) (neg2 b47)

theorem d2787 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b94 : ¬ v 94 := u7x0 (d2782 v h) b92 (neg2 b85) b4 (neg2 b51) (neg2 b50) b86
  have b15 : ¬ v 15 := u8x0 (d2783 v h) b94 b92 (neg2 b85) b4 (neg2 b51) (neg2 b75) (neg2 b88)
  have b60 : ¬ v 60 := u8x0 (d2786 v h) b94 b92 (neg2 b85) b4 (neg2 b51) (neg2 b75) (neg2 b88)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b91 : ¬ v 91 := u5x0 (d1975 v h) (neg2 b59) (neg2 b32) (neg2 b53) (neg2 b14)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b21 : ¬ v 21 := u4x1 h.g2.c291 (neg2 b20) (neg2 b32) (neg2 b33)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b121 : ¬ v 121 := u3x1 (d2378 v h) b21 (neg2 b88)
  have b138 : v 138 := u7x2 (d1523 v h) (neg2 b80) b104 b121 b21 b15 (neg2 b53)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  exact u3x3 h.g6.c870 (neg2 b138) (neg2 b56) b21

theorem d2788 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 15 ∨ ¬ v 85 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  exact u4x4 h.g1.c261 (neg2 b14) (neg2 b15) (neg2 b44) (neg2 b45)

theorem d2789 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 92 ∨ ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b63 : ¬ v 63 := u4x0 (d2788 v h) (neg2 b15) (neg2 b85) (neg2 b88)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b60 : ¬ v 60 := u4x1 (d2567 v h) (neg2 b64) (neg2 b75) (neg2 b92)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  exact u4x4 h.g1.c231 (neg2 b14) (neg2 b15) (neg2 b32) (neg2 b33)

theorem d2790 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 25 ∨ ¬ v 92 ∨ ¬ v 85 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : ¬ v 64 := u4x0 (d2567 v h) (neg2 b60) (neg2 b75) (neg2 b92)
  have b28 : ¬ v 28 := u5x1 (d2778 v h) (neg2 b60) (neg2 b25) (neg2 b92) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b58 : ¬ v 58 := u3x1 h.g3.c520 (neg2 b92) b28
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  exact u4x4 h.g2.c366 (neg2 b26) (neg2 b27) (neg2 b44) (neg2 b45)

theorem d2791 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 32 ∨ ¬ v 33 ∨ v 104 ∨ v 15 ∨ ¬ v 25 ∨ ¬ v 19 ∨ v 94 ∨ ¬ v 56 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : ¬ v 27 := u4x1 h.g2.c336 (neg2 b26) (neg2 b32) (neg2 b33)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b121 : ¬ v 121 := u5x0 (d1704 v h) (neg2 b25) (neg2 b19) (neg2 b58) (neg2 b56)
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  exact u7x7 (d2375 v h) (neg2 b81) b27 b121 b104 b138 b15 (neg2 b53)

theorem d2792 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b3 : ¬ v 3 := u6x0 (d2781 v h) (neg2 b85) b4 (neg2 b51) (neg2 b75) (neg2 b88)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b92 : v 92 := u6x0 (d2787 v h) (neg2 b85) b4 (neg2 b51) (neg2 b75) b86
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b94 : ¬ v 94 := u6x0 (d2569 v h) (neg2 b53) (neg2 b85) (neg2 b14) (neg2 b75) (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b25 : v 25 := u6x0 (d2521 v h) b97 b131 b114 b94 (neg2 b75)
  have b15 : ¬ v 15 := u5x0 (d2789 v h) (neg2 b92) (neg2 b85) (neg2 b75) (neg2 b88)
  have b60 : ¬ v 60 := u6x0 (d2790 v h) (neg2 b25) (neg2 b92) (neg2 b85) (neg2 b75) (neg2 b88)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b95 : v 95 := u12x0 (d2791 v h) (neg2 b32) (neg2 b33) b104 b15 (neg2 b25) (neg2 b19) b94 (neg2 b56) (neg2 b85) b4 (neg2 b88)
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u4x4 h.g2.c381 (neg2 b32) (neg2 b33) (neg2 b38) (neg2 b39)

theorem d2793 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 92 ∨ ¬ v 3 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : ¬ v 15 := u5x1 (d2047 v h) (neg2 b94) (neg2 b53) (neg2 b51) (neg2 b6)
  have b91 : ¬ v 91 := u4x0 (d2089 v h) (neg2 b94) (neg2 b53) (neg2 b51)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b21 : ¬ v 21 := u4x3 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b121 : ¬ v 121 := u3x1 (d2378 v h) b21 (neg2 b88)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  exact u7x7 (d1523 v h) (neg2 b80) b104 b138 b121 b21 b15 (neg2 b53)

theorem d2794 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 26 ∨ v 94 ∨ v 92 ∨ ¬ v 3 ∨ v 85 ∨ v 4 ∨ ¬ v 6 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b15)
  have b91 : ¬ v 91 := u5x0 (d2015 v h) (neg2 b51) (neg2 b15) (neg2 b53) (neg2 b6)
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  exact u4x4 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d2795 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 101 ∨ ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b44 : v 44 := u3x2 h.g4.c598 (neg2 b101) (neg2 b64)
  exact u4x4 h.g2.c361 (neg2 b25) (neg2 b26) (neg2 b43) (neg2 b44)

end Cached8101.SixReverse
