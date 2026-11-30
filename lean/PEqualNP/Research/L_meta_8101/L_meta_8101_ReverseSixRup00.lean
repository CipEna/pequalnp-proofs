import PEqualNP.Research.L_meta_8101.L_meta_8101_ReverseSixInput

namespace Cached8101.SixReverse

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d956 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 86 ∨ ¬ v 77 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u3x0 h.g3.c459 (neg2 b49) b2
  have b87 : ¬ v 87 := u3x0 h.g3.c475 (neg2 b77) b2
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d964 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 10 ∨ ¬ v 52 ∨ ¬ v 47 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  exact u4x4 h.g1.c184 (neg2 b3) (neg2 b10) (neg2 b43) (neg2 b47)

theorem d977 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 5 ∨ ¬ v 88 ∨ ¬ v 2 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20) (neg2 b21)

theorem d978 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 9 ∨ ¬ v 50 ∨ ¬ v 47 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  exact u4x4 h.g0.c103 (neg2 b7) (neg2 b9) (neg2 b46) (neg2 b47)

theorem d979 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 6 ∨ ¬ v 88 ∨ ¬ v 8 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g1.c145 (neg2 b6) (neg2 b8) (neg2 b27) (neg2 b28)

theorem d985 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 75 ∨ v 120 ∨ v 103 ∨ ¬ v 88 ∨ ¬ v 50 ∨ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b71 : ¬ v 71 := u4x0 h.g4.c607 b103 b104 b105
  have b72 : ¬ v 72 := u4x0 h.g5.c732 b120 b121 b122
  have b73 : ¬ v 73 := u4x0 h.g6.c857 b137 b138 b139
  exact u3x3 h.g2.c431 b71 b72 b73

theorem d989 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 88 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b59 : v 59 := u2x1 h.g4.c608 (neg2 b103)
  have b15 : v 15 := u3x2 h.g4.c611 (neg2 b103) (neg2 b53)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  exact u4x4 h.g1.c227 (neg2 b13) (neg2 b15) (neg2 b31) (neg2 b33)

theorem d991 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 88 ∨ ¬ v 64 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b90 : ¬ v 90 := u3x0 h.g3.c506 (neg2 b84) b45
  have b89 : ¬ v 89 := u3x0 h.g3.c498 (neg2 b64) b45
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d995 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 16 ∨ ¬ v 91 ∨ ¬ v 13 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g1.c228 (neg2 b13) (neg2 b16) (neg2 b31) (neg2 b34)

theorem d1005 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 59 ∨ ¬ v 91 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  exact u5x5 (d995 v h) (neg2 b59) (neg2 b16) (neg2 b91) (neg2 b13) (neg2 b74)

theorem d1006 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 91 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  exact u4x4 h.g1.c153 (neg2 b3) (neg2 b8) (neg2 b31) (neg2 b34)

theorem d1011 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 91 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b3 : v 3 := u3x2 h.g2.c434 (neg2 b74) (neg2 b51)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  exact u4x4 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b13) (neg2 b16)

theorem d1017 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 85 ∨ ¬ v 74 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b61 : v 61 := u2x1 h.g5.c683 (neg2 b114)
  have b1 : v 1 := u3x2 h.g5.c684 (neg2 b114) (neg2 b49)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  exact u4x4 h.g0.c76 (neg2 b1) (neg2 b2) (neg2 b37) (neg2 b38)

theorem d1018 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 66 ∨ v 97 ∨ v 99 ∨ ¬ v 80 ∨ ¬ v 74 ∨ v 131 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b98 : ¬ v 98 := u3x0 h.g4.c570 (neg2 b56) b19
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d1020 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 97 ∨ v 114 ∨ v 99 ∨ ¬ v 80 ∨ ¬ v 74 ∨ v 131 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b66 : v 66 := u7x1 (d1018 v h) b19 b97 b99 (neg2 b80) (neg2 b74) b131
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b115 : ¬ v 115 := u3x0 h.g5.c695 (neg2 b56) b19
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  exact u4x4 h.g5.c682 (neg2 b66) b114 b115 b116

theorem d1027 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 1 ∨ ¬ v 31 ∨ ¬ v 59 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  exact u4x4 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b31) (neg2 b32)

theorem d1039 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 7 ∨ ¬ v 91 ∨ ¬ v 85 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  exact u4x4 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14) (neg2 b16)

theorem d1042 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 88 ∨ ¬ v 59 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b2 : v 2 := u3x2 h.g3.c459 (neg2 b85) (neg2 b49)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b32) (neg2 b33)

theorem d1045 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 71 ∨ v 139 ∨ v 122 ∨ v 120 ∨ ¬ v 54 ∨ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b73 : ¬ v 73 := u4x0 h.g6.c857 b137 b138 b139
  have b72 : ¬ v 72 := u4x0 h.g5.c732 b120 b121 b122
  exact u3x3 h.g2.c431 b71 b72 b73

theorem d1050 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 31 ∨ ¬ v 74 ∨ ¬ v 35 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u3x2 h.g4.c539 (neg2 b94) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g2.c379 (neg2 b31) (neg2 b35) (neg2 b37) (neg2 b41)

theorem d1082 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 121 ∨ v 138 ∨ v 104 ∨ v 120 ∨ v 103 ∨ v 15 ∨ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b71 : ¬ v 71 := u4x0 h.g4.c607 b103 b104 b105
  have b72 : ¬ v 72 := u4x0 h.g5.c732 b120 b121 b122
  have b73 : ¬ v 73 := u4x0 h.g6.c857 b137 b138 b139
  exact u3x3 h.g2.c431 b71 b72 b73

theorem d1086 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 121 ∨ v 138 ∨ v 104 ∨ v 120 ∨ v 103 ∨ v 6 ∨ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b139 : ¬ v 139 := u3x0 h.g6.c876 (neg2 b78) b6
  have b71 : ¬ v 71 := u4x0 h.g4.c607 b103 b104 b105
  have b72 : ¬ v 72 := u4x0 h.g5.c732 b120 b121 b122
  have b73 : ¬ v 73 := u4x0 h.g6.c857 b137 b138 b139
  exact u3x3 h.g2.c431 b71 b72 b73

theorem d1091 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 60 ∨ ¬ v 52 ∨ ¬ v 35 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  exact u4x4 h.g1.c154 (neg2 b3) (neg2 b10) (neg2 b31) (neg2 b35)

theorem d1096 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 77 ∨ v 75 ∨ v 120 ∨ v 103 ∨ ¬ v 50 ∨ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b88 : ¬ v 88 := u7x4 (d985 v h) b5 b75 b120 b103 (neg2 b50) b137
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  exact u3x3 h.g3.c500 (neg2 b90) (neg2 b77) b5

theorem d1103 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 104 ∨ v 138 ∨ v 121 ∨ ¬ v 51 ∨ ¬ v 78 ∨ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  exact u8x8 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b6 b137

theorem d1110 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 17 ∨ ¬ v 54 ∨ ¬ v 9 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g5.c742 (neg2 b121) (neg2 b50)
  have b15 : v 15 := u3x2 h.g5.c744 (neg2 b121) (neg2 b54)
  exact u4x4 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b15) (neg2 b17)

theorem d1116 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 13 ∨ ¬ v 43 ∨ ¬ v 54 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  exact u4x4 h.g1.c256 (neg2 b13) (neg2 b14) (neg2 b43) (neg2 b44)

theorem d1123 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 139 ∨ v 122 ∨ v 120 ∨ v 105 ∨ v 103 ∨ v 137 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b71 : v 71 := u7x1 (d1045 v h) b15 b139 b122 b120 (neg2 b54) b137
  exact u4x4 h.g4.c607 (neg2 b71) b103 b104 b105

theorem d1125 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 2 ∨ ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b20) (neg2 b23)

theorem d1127 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 46 ∨ ¬ v 92 ∨ ¬ v 45 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  exact u4x4 h.g2.c400 (neg2 b33) (neg2 b34) (neg2 b45) (neg2 b46)

theorem d1129 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 94 ∨ ¬ v 64 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b96 : ¬ v 96 := u3x0 h.g4.c556 (neg2 b84) b47
  have b95 : ¬ v 95 := u3x0 h.g4.c548 (neg2 b64) b47
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d1134 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 119 ∨ v 136 ∨ v 102 ∨ v 118 ∨ v 101 ∨ v 135 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b68 : ¬ v 68 := u4x0 h.g4.c582 b100 b101 b102
  have b69 : ¬ v 69 := u4x0 h.g5.c707 b117 b118 b119
  have b70 : ¬ v 70 := u4x0 h.g6.c832 b134 b135 b136
  exact u3x3 h.g2.c430 b68 b69 b70

theorem d1136 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 131 ∨ v 114 ∨ v 97 ∨ v 98 ∨ v 115 ∨ v 132 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b133 : ¬ v 133 := u3x0 h.g6.c825 (neg2 b77) b1
  have b116 : ¬ v 116 := u3x0 h.g5.c700 (neg2 b77) b1
  have b99 : ¬ v 99 := u3x0 h.g4.c575 (neg2 b77) b1
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d1138 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 17 ∨ ¬ v 50 ∨ ¬ v 9 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  exact u4x4 h.g0.c28 (neg2 b7) (neg2 b9) (neg2 b16) (neg2 b17)

theorem d1140 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 1 ∨ ¬ v 76 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u3x2 h.g3.c456 (neg2 b76) (neg2 b84)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b46 : v 46 := u3x2 h.g4.c531 (neg2 b93) (neg2 b84)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  exact u4x4 h.g0.c93 (neg2 b1) (neg2 b7) (neg2 b43) (neg2 b46)

theorem d1142 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 95 ∨ ¬ v 63 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b96 : ¬ v 96 := u3x0 h.g4.c556 (neg2 b84) b47
  have b94 : ¬ v 94 := u3x0 h.g4.c540 (neg2 b63) b47
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d1143 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 4 ∨ ¬ v 50 ∨ v 135 ∨ ¬ v 51 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b118 : ¬ v 118 := u3x0 h.g5.c717 (neg2 b50) b2
  have b101 : ¬ v 101 := u3x0 h.g4.c592 (neg2 b50) b2
  have b102 : ¬ v 102 := u3x0 h.g4.c600 (neg2 b77) b2
  have b136 : ¬ v 136 := u3x0 h.g6.c850 (neg2 b77) b2
  have b119 : ¬ v 119 := u3x0 h.g5.c725 (neg2 b77) b2
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d1144 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 85 ∨ ¬ v 89 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : ¬ v 39 := u4x2 h.g0.c86 (neg2 b5) (neg2 b9) (neg2 b41)
  have b38 : ¬ v 38 := u4x2 h.g0.c83 (neg2 b2) (neg2 b9) (neg2 b41)
  have b62 : ¬ v 62 := u3x1 h.g3.c497 (neg2 b89) b39
  have b61 : ¬ v 61 := u3x1 h.g3.c464 (neg2 b85) b38
  exact u2x2 h.g2.c427 b61 b62

theorem d1149 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 63 ∨ ¬ v 47 ∨ ¬ v 41 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g2.c418 (neg2 b40) (neg2 b41) (neg2 b46) (neg2 b47)

theorem d1150 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 2 ∨ ¬ v 50 ∨ ¬ v 14 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  exact u4x4 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14) (neg2 b16)

theorem d1152 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 86 ∨ v 88 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : v 45 := u4x0 (d991 v h) b88 (neg2 b64) (neg2 b84)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  exact u4x4 h.g0.c96 (neg2 b2) (neg2 b5) (neg2 b44) (neg2 b45)

theorem d1154 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 49 ∨ v 98 ∨ v 115 ∨ v 132 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  exact u8x8 (d1136 v h) b1 b131 b114 b97 b98 b115 b132 (neg2 b77)

theorem d1158 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 51 ∨ v 98 ∨ v 115 ∨ v 1 ∨ v 132 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  exact u8x8 (d1136 v h) b1 b131 b114 b97 b98 b115 b132 (neg2 b77)

theorem d1161 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 17 ∨ ¬ v 50 ∨ ¬ v 9 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  exact u4x4 h.g0.c23 (neg2 b2) (neg2 b9) (neg2 b14) (neg2 b17)

theorem d1170 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 120 ∨ v 103 ∨ v 122 ∨ v 105 ∨ v 15 ∨ ¬ v 49 ∨ ¬ v 77 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d1173 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 14 ∨ ¬ v 2 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 77 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  exact u9x9 (d1170 v h) b5 b120 b103 b122 b105 b15 (neg2 b49) (neg2 b77) (neg2 b54)

theorem d1187 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 70 ∨ v 101 ∨ v 118 ∨ ¬ v 57 ∨ v 119 ∨ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b100 : ¬ v 100 := u3x0 h.g4.c588 (neg2 b57) b26
  have b117 : ¬ v 117 := u3x0 h.g5.c713 (neg2 b57) b26
  have b68 : ¬ v 68 := u4x0 h.g4.c582 b100 b101 b102
  have b69 : ¬ v 69 := u4x0 h.g5.c707 b117 b118 b119
  exact u3x3 h.g2.c430 b68 b69 b70

theorem d1193 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 45 ∨ ¬ v 64 ∨ v 93 ∨ ¬ v 89 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u5x0 (d1125 v h) (neg2 b2) (neg2 b94) (neg2 b85) (neg2 b9)
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b60 : ¬ v 60 := u5x0 (d1127 v h) (neg2 b46) (neg2 b92) (neg2 b45) (neg2 b89)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b9) (neg2 b32) (neg2 b35)

theorem d1198 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 38 ∨ ¬ v 61 ∨ ¬ v 44 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g2.c406 (neg2 b37) (neg2 b38) (neg2 b43) (neg2 b44)

theorem d1199 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 17 ∨ ¬ v 63 ∨ v 93 ∨ ¬ v 85 ∨ ¬ v 9 ∨ v 76 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b74 : ¬ v 74 := u5x0 (d1198 v h) (neg2 b38) (neg2 b61) (neg2 b44) (neg2 b63)
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b92 : ¬ v 92 := u5x0 (d1138 v h) (neg2 b17) (neg2 b50) (neg2 b9) (neg2 b54)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g2.c412 (neg2 b38) (neg2 b40) (neg2 b44) (neg2 b46)

theorem d1206 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 85 ∨ v 95 ∨ ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b47 : v 47 := u4x0 (d1142 v h) b95 (neg2 b63) (neg2 b84)
  exact u4x4 h.g0.c98 (neg2 b2) (neg2 b9) (neg2 b44) (neg2 b47)

theorem d1213 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 43 ∨ ¬ v 74 ∨ ¬ v 94 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b41 : v 41 := u3x2 h.g4.c539 (neg2 b94) (neg2 b61)
  exact u4x4 h.g2.c409 (neg2 b37) (neg2 b41) (neg2 b43) (neg2 b47)

theorem d1217 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 15 ∨ ¬ v 49 ∨ ¬ v 77 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  exact u9x9 (d1170 v h) b5 b120 b103 b122 b105 b15 (neg2 b49) (neg2 b77) (neg2 b54)

theorem d1218 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 52 ∨ v 117 ∨ v 100 ∨ v 134 ∨ v 119 ∨ v 136 ∨ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b69 : ¬ v 69 := u4x0 h.g5.c707 b117 b118 b119
  have b68 : ¬ v 68 := u4x0 h.g4.c582 b100 b101 b102
  have b70 : ¬ v 70 := u4x0 h.g6.c832 b134 b135 b136
  exact u3x3 h.g2.c430 b68 b69 b70

theorem d1221 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 114 ∨ v 97 ∨ ¬ v 50 ∨ v 131 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  exact u8x8 (d1136 v h) b1 b131 b114 b97 b98 b115 b132 (neg2 b77)

theorem d1223 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 50 ∨ ¬ v 77 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d1229 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 52 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  exact u4x4 h.g0.c113 (neg2 b4) (neg2 b10) (neg2 b14) (neg2 b17)

theorem d1230 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 1 ∨ ¬ v 52 ∨ ¬ v 49 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b98 : ¬ v 98 := u3x0 h.g4.c568 (neg2 b52) b3
  have b115 : ¬ v 115 := u3x0 h.g5.c693 (neg2 b52) b3
  have b132 : ¬ v 132 := u3x0 h.g6.c818 (neg2 b52) b3
  exact u6x6 (d1154 v h) b1 (neg2 b49) b98 b115 b132 (neg2 b77)

theorem d1232 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 89 ∨ ¬ v 4 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  exact u4x4 h.g1.c156 (neg2 b4) (neg2 b6) (neg2 b32) (neg2 b33)

theorem d1233 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 70 ∨ v 100 ∨ v 117 ∨ v 119 ∨ v 102 ∨ ¬ v 4 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b60 : ¬ v 60 := u4x0 (d1232 v h) (neg2 b89) (neg2 b4) (neg2 b86)
  have b101 : ¬ v 101 := u2x0 h.g4.c591 b60
  have b68 : ¬ v 68 := u4x0 h.g4.c582 b100 b101 b102
  have b69 : v 69 := u3x1 h.g2.c430 b68 b70
  have b118 : v 118 := u4x2 h.g5.c707 (neg2 b69) b117 b119
  have b62 : v 62 := u2x1 h.g5.c716 (neg2 b118)
  have b39 : v 39 := u3x2 h.g3.c497 (neg2 b89) (neg2 b62)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  exact u4x4 h.g1.c171 (neg2 b4) (neg2 b6) (neg2 b38) (neg2 b39)

theorem d1238 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g3.c497 (neg2 b89) (neg2 b62)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  exact u4x4 h.g2.c381 (neg2 b32) (neg2 b33) (neg2 b38) (neg2 b39)

theorem d1241 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  exact u4x4 h.g2.c396 (neg2 b32) (neg2 b33) (neg2 b44) (neg2 b45)

theorem d1243 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  exact u4x4 h.g2.c336 (neg2 b26) (neg2 b27) (neg2 b32) (neg2 b33)

theorem d1245 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 54 ∨ ¬ v 32 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  exact u4x4 h.g1.c226 (neg2 b13) (neg2 b14) (neg2 b31) (neg2 b32)

theorem d1248 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 33 ∨ ¬ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b5 : v 5 := u3x2 h.g3.c492 (neg2 b89) (neg2 b50)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b32) (neg2 b33)

theorem d1249 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 49 ∨ ¬ v 14 ∨ v 4 ∨ ¬ v 33 ∨ ¬ v 54 ∨ ¬ v 32 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u7x2 (d1173 v h) (neg2 b32) (neg2 b14) (neg2 b33) (neg2 b49) (neg2 b77) (neg2 b54)
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b102 : ¬ v 102 := u3x0 h.g4.c600 (neg2 b77) b2
  have b136 : ¬ v 136 := u3x0 h.g6.c850 (neg2 b77) b2
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b119 : ¬ v 119 := u3x0 h.g5.c725 (neg2 b77) b2
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d1250 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 122 ∨ ¬ v 81 ∨ ¬ v 57 ∨ v 15 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b139 : ¬ v 139 := u3x0 h.g6.c879 (neg2 b81) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b105 : ¬ v 105 := u3x0 h.g5.c629 (neg2 b81) b27
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d1251 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 43 ∨ ¬ v 74 ∨ v 95 ∨ ¬ v 57 ∨ ¬ v 61 ∨ v 135 ∨ v 101 ∨ v 118 ∨ v 15 ∨ ¬ v 33 ∨ ¬ v 54 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b41 : ¬ v 41 := u4x1 h.g2.c409 (neg2 b37) (neg2 b43) (neg2 b47)
  have b94 : ¬ v 94 := u5x3 (d1213 v h) (neg2 b61) (neg2 b43) (neg2 b74) (neg2 b47)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b83 : ¬ v 83 := u3x1 h.g4.c555 (neg2 b96) b41
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b27 : v 27 := u6x0 (d1250 v h) b122 (neg2 b81) (neg2 b57) b15 (neg2 b54)
  have b26 : ¬ v 26 := u4x0 h.g2.c336 (neg2 b27) (neg2 b32) (neg2 b33)
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  have b102 : ¬ v 102 := u3x0 h.g4.c604 (neg2 b81) b26
  have b70 : v 70 := u7x1 (d1187 v h) b26 b101 b118 (neg2 b57) b119 b102
  have b134 : v 134 := u4x1 h.g6.c832 (neg2 b70) b135 b136
  exact u3x3 h.g6.c838 (neg2 b134) (neg2 b57) b26

theorem d1252 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 81 ∨ v 136 ∨ ¬ v 57 ∨ v 4 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b100 : ¬ v 100 := u3x0 h.g4.c588 (neg2 b57) b26
  have b117 : ¬ v 117 := u3x0 h.g5.c713 (neg2 b57) b26
  have b119 : ¬ v 119 := u3x0 h.g5.c729 (neg2 b81) b26
  have b102 : ¬ v 102 := u3x0 h.g4.c604 (neg2 b81) b26
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d1253 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b4 : ¬ v 4 := u4x2 (d1232 v h) (neg2 b60) (neg2 b89) (neg2 b86)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b62 : ¬ v 62 := u5x0 (d1238 v h) (neg2 b33) (neg2 b89) (neg2 b32) (neg2 b86)
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b64 : ¬ v 64 := u5x0 (d1241 v h) (neg2 b33) (neg2 b89) (neg2 b32) (neg2 b86)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b58 : ¬ v 58 := u5x0 (d1243 v h) (neg2 b33) (neg2 b89) (neg2 b32) (neg2 b86)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b75 : ¬ v 75 := u5x0 (d1245 v h) (neg2 b14) (neg2 b54) (neg2 b32) (neg2 b60)
  have b50 : ¬ v 50 := u5x0 (d1248 v h) (neg2 b33) (neg2 b89) (neg2 b32) (neg2 b86)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b77 : ¬ v 77 := u8x0 (d1249 v h) (neg2 b49) (neg2 b14) b4 (neg2 b33) (neg2 b54) (neg2 b32) (neg2 b52)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b47 : ¬ v 47 := u13x0 (d1251 v h) (neg2 b43) (neg2 b74) b95 (neg2 b57) (neg2 b61) b135 b101 b118 b15 (neg2 b33) (neg2 b54) (neg2 b32)
  have b84 : ¬ v 84 := u4x3 (d1142 v h) b47 b95 (neg2 b63)
  have b94 : ¬ v 94 := u3x0 h.g4.c540 (neg2 b63) b47
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b26 : v 26 := u6x0 (d1252 v h) (neg2 b81) b136 (neg2 b57) b4 (neg2 b52)
  have b27 : ¬ v 27 := u4x1 h.g2.c336 (neg2 b26) (neg2 b32) (neg2 b33)
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  exact u6x6 (d1250 v h) b27 b122 (neg2 b81) (neg2 b57) b15 (neg2 b54)

theorem d1254 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 57 ∨ ¬ v 81 ∨ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b88 : ¬ v 88 := u3x0 h.g3.c487 (neg2 b57) b27
  have b90 : ¬ v 90 := u3x0 h.g3.c503 (neg2 b81) b27
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d1255 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 137 ∨ ¬ v 25 ∨ ¬ v 74 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b39 : v 39 := u3x2 h.g6.c865 (neg2 b137) (neg2 b61)
  exact u4x4 h.g2.c347 (neg2 b25) (neg2 b27) (neg2 b37) (neg2 b39)

theorem d1256 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 14 ∨ ¬ v 54 ∨ ¬ v 4 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g4.c569 (neg2 b98) (neg2 b54)
  have b3 : v 3 := u3x2 h.g4.c568 (neg2 b98) (neg2 b52)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d1257 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 65 ∨ v 103 ∨ v 132 ∨ v 115 ∨ ¬ v 25 ∨ ¬ v 49 ∨ v 15 ∨ ¬ v 14 ∨ v 133 ∨ ¬ v 79 ∨ v 121 ∨ v 138 ∨ v 104 ∨ ¬ v 27 ∨ ¬ v 96 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b114 : ¬ v 114 := u2x0 h.g5.c683 b61
  have b120 : ¬ v 120 := u2x0 h.g5.c733 b61
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b137 : v 137 := u8x7 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15
  have b41 : ¬ v 41 := u4x3 h.g1.c248 (neg2 b14) (neg2 b17) (neg2 b38)
  have b5 : v 5 := u3x2 h.g6.c859 (neg2 b137) (neg2 b49)
  have b83 : ¬ v 83 := u3x1 h.g4.c555 (neg2 b96) b41
  have b1 : ¬ v 1 := u4x0 h.g0.c47 (neg2 b5) (neg2 b25) (neg2 b27)
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d1258 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 54 ∨ v 133 ∨ ¬ v 90 ∨ ¬ v 57 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u4x0 (d1254 v h) (neg2 b57) (neg2 b81) b89
  have b26 : ¬ v 26 := u4x0 h.g2.c336 (neg2 b27) (neg2 b32) (neg2 b33)
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  have b4 : v 4 := u6x4 (d1252 v h) b26 (neg2 b81) b136 (neg2 b57) (neg2 b52)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b98 : ¬ v 98 := u5x0 (d1256 v h) (neg2 b14) (neg2 b54) (neg2 b4) (neg2 b52)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b35 : ¬ v 35 := u4x3 h.g1.c233 (neg2 b14) (neg2 b17) (neg2 b32)
  have b82 : ¬ v 82 := u3x1 h.g4.c554 (neg2 b96) b35
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g1.c156 (neg2 b4) (neg2 b32) (neg2 b33)
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b31 : ¬ v 31 := u4x2 h.g2.c332 (neg2 b25) (neg2 b27) (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g5.c697 (neg2 b60) b31
  have b132 : ¬ v 132 := u3x0 h.g6.c822 (neg2 b60) b31
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b61 : v 61 := u17x0 (d1257 v h) b65 b103 b132 b115 (neg2 b25) (neg2 b49) b15 (neg2 b14) b133 (neg2 b79) b121 b138 b104 (neg2 b27) (neg2 b96) (neg2 b86)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b137 : ¬ v 137 := u5x1 (d1255 v h) (neg2 b61) (neg2 b25) (neg2 b74) (neg2 b27)
  have b39 : ¬ v 39 := u4x3 h.g2.c347 (neg2 b25) (neg2 b27) (neg2 b37)
  have b120 : v 120 := u8x4 (d1082 v h) (neg2 b79) b121 b138 b104 b103 b15 b137
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b5 : v 5 := u3x2 h.g5.c734 (neg2 b120) (neg2 b49)
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b1 : ¬ v 1 := u4x0 h.g0.c47 (neg2 b5) (neg2 b25) (neg2 b27)
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d1259 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 133 ∨ ¬ v 90 ∨ ¬ v 57 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u4x0 (d1254 v h) (neg2 b57) (neg2 b81) b89
  have b26 : ¬ v 26 := u4x0 h.g2.c336 (neg2 b27) (neg2 b32) (neg2 b33)
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  have b4 : v 4 := u6x4 (d1252 v h) b26 (neg2 b81) b136 (neg2 b57) (neg2 b52)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b75 : ¬ v 75 := u5x0 (d1245 v h) (neg2 b14) (neg2 b54) (neg2 b32) (neg2 b60)
  have b98 : ¬ v 98 := u5x0 (d1256 v h) (neg2 b14) (neg2 b54) (neg2 b4) (neg2 b52)
  have b74 : ¬ v 74 := u9x0 (d1258 v h) (neg2 b54) b133 (neg2 b90) (neg2 b57) (neg2 b96) (neg2 b33) (neg2 b86) (neg2 b60)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b9 : v 9 := u3x2 h.g4.c550 (neg2 b96) (neg2 b77)
  have b31 : ¬ v 31 := u4x2 h.g2.c332 (neg2 b25) (neg2 b27) (neg2 b33)
  have b50 : ¬ v 50 := u5x2 (d1161 v h) (neg2 b86) (neg2 b17) (neg2 b9) (neg2 b54)
  have b1 : ¬ v 1 := u4x0 h.g0.c19 (neg2 b9) (neg2 b13) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g5.c697 (neg2 b60) b31
  have b132 : ¬ v 132 := u3x0 h.g6.c822 (neg2 b60) b31
  have b49 : v 49 := u2x0 h.g2.c421 b50
  exact u6x6 (d1154 v h) b1 (neg2 b49) b98 b115 b132 (neg2 b77)

theorem d1260 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 53 ∨ ¬ v 79 ∨ v 121 ∨ v 138 ∨ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d1261 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 15 ∨ ¬ v 90 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b41 : v 41 := u3x2 h.g4.c555 (neg2 b96) (neg2 b83)
  have b39 : v 39 := u3x2 h.g3.c505 (neg2 b90) (neg2 b83)
  exact u4x4 h.g1.c251 (neg2 b15) (neg2 b17) (neg2 b39) (neg2 b41)

theorem d1262 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 74 ∨ ¬ v 15 ∨ ¬ v 79 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : ¬ v 31 := u4x2 h.g2.c332 (neg2 b25) (neg2 b27) (neg2 b33)
  have b13 : ¬ v 13 := u4x0 h.g1.c212 (neg2 b15) (neg2 b25) (neg2 b27)
  have b75 : ¬ v 75 := u3x0 h.g2.c446 (neg2 b60) b31
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d1263 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  exact u4x4 h.g1.c151 (neg2 b3) (neg2 b4) (neg2 b31) (neg2 b32)

theorem d1264 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 15 ∨ ¬ v 79 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 81 ∨ ¬ v 33 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u7x0 (d1262 v h) b74 (neg2 b15) (neg2 b79) (neg2 b27) (neg2 b33) (neg2 b60)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  exact u3x3 h.g3.c453 (neg2 b76) (neg2 b81) b25

theorem d1265 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 79 ∨ v 75 ∨ v 121 ∨ v 138 ∨ v 104 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 81 ∨ ¬ v 33 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b74 : v 74 := u8x0 (d1264 v h) (neg2 b15) (neg2 b79) b75 (neg2 b27) (neg2 b81) (neg2 b33) (neg2 b60)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  exact u4x4 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25) (neg2 b27)

theorem d1266 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 57 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u4x0 (d1254 v h) (neg2 b57) (neg2 b81) b89
  have b26 : ¬ v 26 := u4x0 h.g2.c336 (neg2 b27) (neg2 b32) (neg2 b33)
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  have b4 : v 4 := u6x4 (d1252 v h) b26 (neg2 b81) b136 (neg2 b57) (neg2 b52)
  have b75 : ¬ v 75 := u4x0 (d1263 v h) (neg2 b4) (neg2 b86) (neg2 b60)
  have b6 : ¬ v 6 := u4x1 h.g1.c156 (neg2 b4) (neg2 b32) (neg2 b33)
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b53 : ¬ v 53 := u11x0 (d1265 v h) (neg2 b79) b75 b121 b138 b104 (neg2 b27) (neg2 b57) (neg2 b81) (neg2 b33) (neg2 b60)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b133 : v 133 := u8x1 (d1259 v h) (neg2 b54) (neg2 b90) (neg2 b57) (neg2 b96) (neg2 b33) (neg2 b86) (neg2 b60)
  have b84 : v 84 := u2x1 h.g6.c824 (neg2 b133)
  have b25 : v 25 := u3x2 h.g6.c829 (neg2 b133) (neg2 b81)
  have b45 : v 45 := u3x2 h.g3.c506 (neg2 b90) (neg2 b84)
  have b44 : ¬ v 44 := u4x2 h.g2.c396 (neg2 b32) (neg2 b33) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g2.c362 (neg2 b25) (neg2 b27) (neg2 b45)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b76 : ¬ v 76 := u3x0 h.g3.c456 (neg2 b84) b43
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  exact u3x3 h.g2.c440 (neg2 b74) (neg2 b63) b43

theorem d1267 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 25 ∨ ¬ v 74 ∨ ¬ v 88 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  exact u4x4 h.g2.c362 (neg2 b25) (neg2 b27) (neg2 b43) (neg2 b45)

theorem d1269 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 44 ∨ ¬ v 64 ∨ ¬ v 4 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  exact u4x4 h.g1.c187 (neg2 b4) (neg2 b8) (neg2 b44) (neg2 b46)

theorem d1270 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 139 ∨ v 99 ∨ v 97 ∨ v 131 ∨ v 114 ∨ ¬ v 25 ∨ ¬ v 74 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b139 : v 139 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : v 21 := u3x2 h.g6.c878 (neg2 b139) (neg2 b80)
  have b19 : v 19 := u7x0 (d1020 v h) b97 b114 b99 (neg2 b80) (neg2 b74) b131
  exact u4x4 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25) (neg2 b27)

theorem d1271 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 74 ∨ ¬ v 53 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g1.c213 (neg2 b13) (neg2 b16) (neg2 b25) (neg2 b28)

theorem d1272 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 88 ∨ v 121 ∨ v 138 ∨ v 104 ∨ ¬ v 4 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 81 ∨ ¬ v 33 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b103 : ¬ v 103 := u3x0 (d989 v h) (neg2 b88) (neg2 b74)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b15 : ¬ v 15 := u4x1 h.g1.c212 (neg2 b13) (neg2 b25) (neg2 b27)
  have b1 : ¬ v 1 := u4x0 h.g0.c47 (neg2 b5) (neg2 b25) (neg2 b27)
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b63 : ¬ v 63 := u5x0 (d1267 v h) (neg2 b25) (neg2 b74) (neg2 b88) (neg2 b27)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b92 : ¬ v 92 := u5x0 (d1269 v h) (neg2 b44) (neg2 b64) (neg2 b4) (neg2 b52)
  have b91 : ¬ v 91 := u4x0 (d1271 v h) (neg2 b74) (neg2 b53) (neg2 b57)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b28 : v 28 := u3x2 h.g4.c528 (neg2 b93) (neg2 b81)
  have b34 : ¬ v 34 := u4x3 h.g2.c340 (neg2 b27) (neg2 b28) (neg2 b33)
  have b82 : ¬ v 82 := u3x1 h.g4.c529 (neg2 b93) b34
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b19 : v 19 := u7x0 (d1020 v h) b97 b114 b99 (neg2 b80) (neg2 b74) b131
  have b139 : ¬ v 139 := u9x1 (d1270 v h) (neg2 b80) b99 b97 b131 b114 (neg2 b25) (neg2 b74) (neg2 b27)
  have b71 : ¬ v 71 := u4x0 h.g4.c607 b103 b104 b105
  have b21 : ¬ v 21 := u4x1 h.g1.c272 (neg2 b19) (neg2 b25) (neg2 b27)
  have b73 : ¬ v 73 := u4x0 h.g6.c857 b137 b138 b139
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b72 : v 72 := u3x1 h.g2.c431 b71 b73
  exact u4x4 h.g5.c732 (neg2 b72) b120 b121 b122

theorem d1273 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 76 ∨ ¬ v 88 ∨ ¬ v 27 ∨ ¬ v 96 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b9 : v 9 := u3x2 h.g4.c550 (neg2 b96) (neg2 b77)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b28 : v 28 := u3x2 h.g4.c528 (neg2 b93) (neg2 b81)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c553 (neg2 b96) (neg2 b80)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b5 : ¬ v 5 := u4x0 h.g0.c55 (neg2 b7) (neg2 b27) (neg2 b28)
  have b21 : ¬ v 21 := u4x1 h.g1.c272 (neg2 b19) (neg2 b25) (neg2 b27)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b20) (neg2 b23)

theorem d1274 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 120 ∨ v 137 ∨ v 103 ∨ ¬ v 77 ∨ v 75 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b5 : v 5 := u7x0 (d1096 v h) (neg2 b77) b75 b120 b103 (neg2 b50) b137
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b32) (neg2 b33)

theorem d1275 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ v 93 ∨ ¬ v 77 ∨ ¬ v 88 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b34 : ¬ v 34 := u4x3 h.g2.c340 (neg2 b27) (neg2 b28) (neg2 b33)
  have b92 : ¬ v 92 := u3x0 h.g3.c521 (neg2 b60) b34
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b59 : ¬ v 59 := u3x1 h.g3.c513 (neg2 b91) b34
  have b15 : ¬ v 15 := u4x0 h.g1.c220 (neg2 b16) (neg2 b27) (neg2 b28)
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b50 : ¬ v 50 := u9x0 (d1274 v h) b120 b137 b103 (neg2 b77) b75 (neg2 b33) (neg2 b32) (neg2 b86)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u4x4 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b27) (neg2 b28)

theorem d1276 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b27 : v 27 := u4x0 (d1254 v h) (neg2 b57) (neg2 b81) b89
  have b26 : ¬ v 26 := u4x0 h.g2.c336 (neg2 b27) (neg2 b32) (neg2 b33)
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  have b4 : v 4 := u6x4 (d1252 v h) b26 (neg2 b81) b136 (neg2 b57) (neg2 b52)
  have b6 : ¬ v 6 := u4x1 h.g1.c156 (neg2 b4) (neg2 b32) (neg2 b33)
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b75 : ¬ v 75 := u4x0 (d1263 v h) (neg2 b4) (neg2 b86) (neg2 b60)
  have b90 : ¬ v 90 := u6x0 (d1266 v h) (neg2 b57) (neg2 b96) (neg2 b33) (neg2 b86) (neg2 b60)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b74 : ¬ v 74 := u11x0 (d1272 v h) (neg2 b88) b121 b138 b104 (neg2 b4) (neg2 b27) (neg2 b57) (neg2 b81) (neg2 b33) (neg2 b86)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b93 : ¬ v 93 := u6x0 (d1273 v h) (neg2 b76) (neg2 b88) (neg2 b27) (neg2 b96) (neg2 b86)
  have b28 : ¬ v 28 := u9x0 (d1275 v h) b93 (neg2 b77) (neg2 b88) b75 (neg2 b27) (neg2 b33) (neg2 b86) (neg2 b60)
  have b91 : ¬ v 91 := u3x0 h.g3.c512 (neg2 b57) b28
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  exact u4x4 h.g1.c157 (neg2 b4) (neg2 b8) (neg2 b32) (neg2 b34)

theorem d1277 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 53 ∨ v 122 ∨ v 105 ∨ v 121 ∨ v 104 ∨ v 139 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b73 : ¬ v 73 := u4x0 h.g6.c857 b137 b138 b139
  have b71 : ¬ v 71 := u4x0 h.g4.c607 b103 b104 b105
  have b72 : ¬ v 72 := u4x0 h.g5.c732 b120 b121 b122
  exact u3x3 h.g2.c431 b71 b72 b73

theorem d1278 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 91 ∨ ¬ v 15 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g1.c265 (neg2 b15) (neg2 b16) (neg2 b45) (neg2 b46)

theorem d1279 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 88 ∨ v 122 ∨ v 105 ∨ v 121 ∨ v 104 ∨ v 139 ∨ v 138 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b34 : ¬ v 34 := u4x3 h.g1.c235 (neg2 b15) (neg2 b16) (neg2 b33)
  have b59 : ¬ v 59 := u3x1 h.g3.c513 (neg2 b91) b34
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b71 : ¬ v 71 := u4x0 h.g4.c607 b103 b104 b105
  have b63 : ¬ v 63 := u4x0 (d1278 v h) (neg2 b91) (neg2 b15) (neg2 b88)
  have b137 : ¬ v 137 := u2x0 h.g6.c858 b63
  have b73 : ¬ v 73 := u4x0 h.g6.c857 b137 b138 b139
  have b72 : v 72 := u3x1 h.g2.c431 b71 b73
  have b120 : v 120 := u4x1 h.g5.c732 (neg2 b72) b121 b122
  have b61 : v 61 := u2x1 h.g5.c733 (neg2 b120)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g1.c250 (neg2 b15) (neg2 b16) (neg2 b39) (neg2 b40)

theorem d1280 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 4 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  exact u4x4 h.g1.c142 (neg2 b4) (neg2 b8) (neg2 b26) (neg2 b28)

theorem d1281 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 132 ∨ v 115 ∨ ¬ v 25 ∨ ¬ v 77 ∨ v 91 ∨ ¬ v 58 ∨ ¬ v 81 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b3 : ¬ v 3 := u4x0 h.g0.c136 (neg2 b4) (neg2 b25) (neg2 b26)
  have b98 : ¬ v 98 := u3x0 h.g4.c568 (neg2 b52) b3
  have b92 : ¬ v 92 := u5x0 (d1280 v h) (neg2 b4) (neg2 b26) (neg2 b58) (neg2 b52)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b28 : v 28 := u3x2 h.g4.c528 (neg2 b93) (neg2 b81)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  have b1 : ¬ v 1 := u4x0 h.g0.c48 (neg2 b7) (neg2 b25) (neg2 b28)
  have b2 : ¬ v 2 := u4x0 h.g0.c52 (neg2 b7) (neg2 b26) (neg2 b28)
  have b49 : ¬ v 49 := u6x1 (d1154 v h) b1 b98 b115 b132 (neg2 b77)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  exact u2x2 h.g2.c421 b49 b50

theorem d1282 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 4 ∨ v 102 ∨ ¬ v 77 ∨ v 117 ∨ v 100 ∨ v 134 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u3x0 h.g6.c850 (neg2 b77) b2
  have b119 : ¬ v 119 := u3x0 h.g5.c725 (neg2 b77) b2
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d1283 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 2 ∨ ¬ v 77 ∨ v 91 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u4x3 h.g2.c337 (neg2 b26) (neg2 b28) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c52 (neg2 b2) (neg2 b26) (neg2 b28)
  have b92 : ¬ v 92 := u3x0 h.g3.c521 (neg2 b60) b34
  have b93 : ¬ v 93 := u3x0 h.g3.c525 (neg2 b77) b7
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d1284 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 91 ∨ ¬ v 58 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u3x0 h.g3.c520 (neg2 b58) b28
  have b93 : ¬ v 93 := u3x0 h.g4.c528 (neg2 b81) b28
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d1285 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 26 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  exact u4x4 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d1286 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 75 ∨ ¬ v 28 ∨ v 117 ∨ v 100 ∨ v 134 ∨ v 91 ∨ ¬ v 15 ∨ ¬ v 88 ∨ ¬ v 26 ∨ ¬ v 96 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b34 : ¬ v 34 := u4x3 h.g2.c337 (neg2 b26) (neg2 b28) (neg2 b32)
  have b92 : ¬ v 92 := u3x0 h.g3.c521 (neg2 b60) b34
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b82 : ¬ v 82 := u3x1 h.g4.c529 (neg2 b93) b34
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b23 : v 23 := u3x2 h.g4.c553 (neg2 b96) (neg2 b80)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b9 : v 9 := u3x2 h.g4.c550 (neg2 b96) (neg2 b77)
  have b2 : ¬ v 2 := u7x1 (d1283 v h) (neg2 b28) (neg2 b77) b91 (neg2 b26) (neg2 b32) (neg2 b60)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b4 : v 4 := u8x1 (d1282 v h) b2 b102 (neg2 b77) b117 b100 b134 (neg2 b52)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b21 : ¬ v 21 := u4x2 h.g0.c41 (neg2 b5) (neg2 b9) (neg2 b23)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b76 : ¬ v 76 := u5x0 (d1285 v h) (neg2 b20) (neg2 b80) (neg2 b26) (neg2 b81)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b1 : ¬ v 1 := u4x0 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b15)
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b3 : v 3 := u5x0 (d1230 v h) b1 (neg2 b52) (neg2 b49) (neg2 b77)
  have b19 : v 19 := u7x0 (d1020 v h) b97 b114 b99 (neg2 b80) (neg2 b74) b131
  exact u4x4 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19) (neg2 b20)

theorem d1287 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b57 : ¬ v 57 := u5x0 (d1276 v h) (neg2 b96) (neg2 b33) (neg2 b86) (neg2 b60)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : ¬ v 27 := u4x1 h.g2.c336 (neg2 b26) (neg2 b32) (neg2 b33)
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b139 : ¬ v 139 := u3x0 h.g6.c879 (neg2 b81) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b105 : ¬ v 105 := u3x0 h.g5.c629 (neg2 b81) b27
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b90 : ¬ v 90 := u3x0 h.g3.c503 (neg2 b81) b27
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b91 : ¬ v 91 := u9x0 (d1279 v h) (neg2 b88) b122 b105 b121 b104 b139 b138 (neg2 b33)
  have b28 : v 28 := u4x0 (d1284 v h) b91 (neg2 b58) (neg2 b81)
  have b34 : ¬ v 34 := u4x3 h.g2.c337 (neg2 b26) (neg2 b28) (neg2 b32)
  have b92 : ¬ v 92 := u3x0 h.g3.c521 (neg2 b60) b34
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b82 : ¬ v 82 := u3x1 h.g4.c529 (neg2 b93) b34
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b31 : ¬ v 31 := u4x2 h.g1.c227 (neg2 b13) (neg2 b15) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b15)
  have b115 : ¬ v 115 := u3x0 h.g5.c697 (neg2 b60) b31
  have b132 : ¬ v 132 := u3x0 h.g6.c822 (neg2 b60) b31
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b19 : v 19 := u7x0 (d1020 v h) b97 b114 b99 (neg2 b80) (neg2 b74) b131
  have b21 : ¬ v 21 := u4x3 h.g1.c197 (neg2 b13) (neg2 b15) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  have b133 : ¬ v 133 := u3x0 h.g6.c829 (neg2 b81) b25
  have b116 : ¬ v 116 := u3x0 h.g5.c704 (neg2 b81) b25
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d1288 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 32 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  exact u4x4 h.g2.c331 (neg2 b25) (neg2 b26) (neg2 b31) (neg2 b32)

theorem d1289 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b57 : ¬ v 57 := u5x0 (d1276 v h) (neg2 b96) (neg2 b33) (neg2 b86) (neg2 b60)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b27 : ¬ v 27 := u4x1 h.g2.c336 (neg2 b26) (neg2 b32) (neg2 b33)
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b139 : ¬ v 139 := u3x0 h.g6.c879 (neg2 b81) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b90 : ¬ v 90 := u3x0 h.g3.c503 (neg2 b81) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b105 : ¬ v 105 := u3x0 h.g5.c629 (neg2 b81) b27
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b14 : ¬ v 14 := u4x0 h.g1.c231 (neg2 b15) (neg2 b32) (neg2 b33)
  have b91 : ¬ v 91 := u9x0 (d1279 v h) (neg2 b88) b122 b105 b121 b104 b139 b138 (neg2 b33)
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b28 : v 28 := u4x0 (d1284 v h) b91 (neg2 b58) (neg2 b81)
  have b74 : ¬ v 74 := u5x0 (d1287 v h) (neg2 b96) (neg2 b33) (neg2 b86) (neg2 b60)
  have b75 : ¬ v 75 := u5x0 (d1288 v h) (neg2 b26) (neg2 b58) (neg2 b32) (neg2 b60)
  have b77 : ¬ v 77 := u13x0 (d1286 v h) b75 (neg2 b28) b117 b100 b134 b91 (neg2 b15) (neg2 b88) (neg2 b26) (neg2 b96) (neg2 b86) (neg2 b60)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  exact u2x2 h.g3.c449 (neg2 b76) b77

theorem d1291 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 117 ∨ v 100 ∨ v 134 ∨ v 4 ∨ ¬ v 77 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b102 : ¬ v 102 := u3x0 h.g4.c600 (neg2 b77) b2
  exact u8x8 (d1282 v h) b2 b4 b102 (neg2 b77) b117 b100 b134 (neg2 b52)

theorem d1292 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 88 ∨ ¬ v 35 ∨ ¬ v 95 ∨ ¬ v 33 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b9 : ¬ v 9 := u4x1 h.g0.c68 (neg2 b2) (neg2 b32) (neg2 b35)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : ¬ v 50 := u3x1 h.g4.c542 (neg2 b95) b9
  exact u2x2 h.g2.c421 b49 b50

theorem d1293 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 4 ∨ ¬ v 77 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  exact u7x7 (d1291 v h) b2 b117 b100 b134 b4 (neg2 b77) (neg2 b52)

theorem d1294 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  have b4 : ¬ v 4 := u4x0 h.g1.c158 (neg2 b10) (neg2 b32) (neg2 b35)
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b88 : ¬ v 88 := u6x1 (d1292 v h) (neg2 b2) (neg2 b35) (neg2 b95) (neg2 b33) (neg2 b32)
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d1295 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 58 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b27 : ¬ v 27 := u4x1 h.g2.c336 (neg2 b26) (neg2 b32) (neg2 b33)
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b75 : ¬ v 75 := u5x0 (d1288 v h) (neg2 b26) (neg2 b58) (neg2 b32) (neg2 b60)
  have b96 : ¬ v 96 := u4x0 (d1289 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b95 : ¬ v 95 := u5x0 (d1294 v h) (neg2 b77) (neg2 b33) (neg2 b86) (neg2 b60)
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b88 : ¬ v 88 := u3x0 h.g3.c487 (neg2 b57) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b50 : ¬ v 50 := u9x0 (d1274 v h) b120 b137 b103 (neg2 b77) b75 (neg2 b33) (neg2 b32) (neg2 b86)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b15 : v 15 := u8x6 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b137
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b31 : ¬ v 31 := u4x2 h.g1.c227 (neg2 b13) (neg2 b15) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b15)
  have b4 : v 4 := u4x1 (d1293 v h) b2 (neg2 b77) (neg2 b86)
  have b115 : ¬ v 115 := u3x0 h.g5.c697 (neg2 b60) b31
  have b132 : ¬ v 132 := u3x0 h.g6.c822 (neg2 b60) b31
  have b3 : v 3 := u5x0 (d1230 v h) b1 (neg2 b52) (neg2 b49) (neg2 b77)
  have b98 : v 98 := u6x2 (d1154 v h) b1 (neg2 b49) b115 b132 (neg2 b77)
  have b25 : ¬ v 25 := u4x2 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b26)
  exact u3x3 h.g4.c571 (neg2 b98) (neg2 b58) b25

theorem d1297 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 90 ∨ ¬ v 74 ∨ ¬ v 58 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b27 : ¬ v 27 := u4x1 h.g2.c336 (neg2 b26) (neg2 b32) (neg2 b33)
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b15 : v 15 := u8x6 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b137
  have b31 : ¬ v 31 := u4x2 h.g2.c331 (neg2 b25) (neg2 b26) (neg2 b32)
  have b14 : ¬ v 14 := u4x0 h.g1.c231 (neg2 b15) (neg2 b32) (neg2 b33)
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b136 : ¬ v 136 := u3x0 h.g6.c852 (neg2 b79) b14
  have b102 : ¬ v 102 := u3x0 h.g4.c602 (neg2 b79) b14
  have b119 : ¬ v 119 := u3x0 h.g5.c727 (neg2 b79) b14
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b100 : ¬ v 100 := u2x0 h.g4.c583 b59
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b91 : ¬ v 91 := u4x0 (d1271 v h) (neg2 b74) (neg2 b53) (neg2 b57)
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b1 : ¬ v 1 := u4x0 h.g0.c19 (neg2 b9) (neg2 b13) (neg2 b17)
  have b4 : v 4 := u8x0 (d1218 v h) (neg2 b52) b117 b100 b134 b119 b136 b102
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b92 : ¬ v 92 := u5x0 (d1280 v h) (neg2 b4) (neg2 b26) (neg2 b58) (neg2 b52)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g1.c197 (neg2 b13) (neg2 b15) (neg2 b21)
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  exact u7x7 (d1020 v h) b19 b97 b114 b99 (neg2 b80) (neg2 b74) b131

theorem d1298 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 4 ∨ ¬ v 79 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b136 : ¬ v 136 := u3x0 h.g6.c852 (neg2 b79) b14
  have b102 : ¬ v 102 := u3x0 h.g4.c602 (neg2 b79) b14
  have b119 : ¬ v 119 := u3x0 h.g5.c727 (neg2 b79) b14
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d1299 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 58 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b75 : ¬ v 75 := u5x0 (d1288 v h) (neg2 b26) (neg2 b58) (neg2 b32) (neg2 b60)
  have b76 : ¬ v 76 := u5x0 (d1295 v h) (neg2 b58) (neg2 b33) (neg2 b86) (neg2 b60)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b27 : ¬ v 27 := u4x1 h.g2.c336 (neg2 b26) (neg2 b32) (neg2 b33)
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b96 : ¬ v 96 := u4x0 (d1289 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b94 : ¬ v 94 := u7x0 (d1297 v h) (neg2 b90) (neg2 b74) (neg2 b58) (neg2 b33) (neg2 b32) (neg2 b86)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  have b4 : ¬ v 4 := u4x0 h.g1.c158 (neg2 b10) (neg2 b32) (neg2 b35)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b17 : ¬ v 17 := u4x1 h.g1.c233 (neg2 b14) (neg2 b32) (neg2 b35)
  have b53 : ¬ v 53 := u6x1 (d1260 v h) b15 (neg2 b79) b121 b138 b104
  have b54 : ¬ v 54 := u3x1 h.g4.c544 (neg2 b95) b17
  exact u2x2 h.g2.c423 b53 b54

theorem d1300 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 1 ∨ ¬ v 119 ∨ v 97 ∨ ¬ v 14 ∨ ¬ v 13 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : v 119 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b20 : v 20 := u3x2 h.g5.c728 (neg2 b119) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  exact u7x7 (d1020 v h) b19 b97 b114 b99 (neg2 b80) (neg2 b74) b131

theorem d1301 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 32 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  exact u4x4 h.g2.c337 (neg2 b26) (neg2 b28) (neg2 b32) (neg2 b34)

theorem d1302 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 7 ∨ ¬ v 91 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x2 h.g2.c381 (neg2 b32) (neg2 b33) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g0.c85 (neg2 b5) (neg2 b7) (neg2 b39)
  have b62 : ¬ v 62 := u3x1 h.g3.c472 (neg2 b86) b38
  have b61 : ¬ v 61 := u3x1 h.g3.c514 (neg2 b91) b40
  exact u2x2 h.g2.c427 b61 b62

theorem d1303 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 35 ∨ ¬ v 95 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b41 : v 41 := u3x2 h.g4.c547 (neg2 b95) (neg2 b62)
  exact u4x4 h.g2.c383 (neg2 b32) (neg2 b35) (neg2 b38) (neg2 b41)

theorem d1304 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 39 ∨ ¬ v 5 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u7x7 (d1302 v h) (neg2 b39) (neg2 b7) (neg2 b91) (neg2 b5) (neg2 b33) (neg2 b32) (neg2 b86)

theorem d1305 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 97 ∨ ¬ v 80 ∨ v 131 ∨ v 114 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  exact u7x7 (d1020 v h) b19 b97 b114 b99 (neg2 b80) (neg2 b74) b131

theorem d1307 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b96 : ¬ v 96 := u4x0 (d1289 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b27 : ¬ v 27 := u4x1 h.g2.c336 (neg2 b26) (neg2 b32) (neg2 b33)
  have b75 : ¬ v 75 := u5x0 (d1288 v h) (neg2 b26) (neg2 b58) (neg2 b32) (neg2 b60)
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b76 : ¬ v 76 := u5x0 (d1295 v h) (neg2 b58) (neg2 b33) (neg2 b86) (neg2 b60)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b90 : ¬ v 90 := u5x0 (d1299 v h) (neg2 b58) (neg2 b33) (neg2 b86) (neg2 b60)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  have b92 : ¬ v 92 := u5x0 (d1301 v h) (neg2 b26) (neg2 b58) (neg2 b32) (neg2 b60)
  have b62 : ¬ v 62 := u5x0 (d1303 v h) (neg2 b35) (neg2 b95) (neg2 b32) (neg2 b86)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b1 : ¬ v 1 := u4x0 h.g0.c77 (neg2 b5) (neg2 b37) (neg2 b39)
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b91 : ¬ v 91 := u7x0 (d1304 v h) (neg2 b39) (neg2 b5) (neg2 b49) (neg2 b33) (neg2 b32) (neg2 b86)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b19 : v 19 := u6x0 (d1305 v h) b97 (neg2 b80) b131 b114 (neg2 b74)
  have b21 : ¬ v 21 := u4x1 h.g2.c302 (neg2 b19) (neg2 b37) (neg2 b39)
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  exact u4x4 h.g1.c242 (neg2 b13) (neg2 b15) (neg2 b37) (neg2 b39)

theorem d1308 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 94 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x2 h.g2.c381 (neg2 b32) (neg2 b33) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g0.c86 (neg2 b5) (neg2 b9) (neg2 b39)
  have b62 : ¬ v 62 := u3x1 h.g3.c472 (neg2 b86) b38
  have b61 : ¬ v 61 := u3x1 h.g4.c539 (neg2 b94) b41
  exact u2x2 h.g2.c427 b61 b62

theorem d1309 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 62 ∨ ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 9 ∨ ¬ v 80 ∨ ¬ v 94 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : ¬ v 39 := u7x0 (d1308 v h) (neg2 b5) (neg2 b9) (neg2 b94) (neg2 b33) (neg2 b32) (neg2 b86)
  have b104 : ¬ v 104 := u3x0 h.g5.c622 (neg2 b62) b39
  have b138 : ¬ v 138 := u3x0 h.g6.c873 (neg2 b62) b39
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b15 : ¬ v 15 := u4x2 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b17)
  have b23 : ¬ v 23 := u4x3 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g4.c537 (neg2 b94) b23
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b21 : ¬ v 21 := u4x1 h.g2.c291 (neg2 b20) (neg2 b32) (neg2 b33)
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  exact u8x8 (d1277 v h) b15 (neg2 b53) b122 b105 b121 b104 b139 b138

theorem d1310 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 9 ∨ ¬ v 80 ∨ ¬ v 94 ∨ ¬ v 57 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b39 : ¬ v 39 := u7x0 (d1308 v h) (neg2 b5) (neg2 b9) (neg2 b94) (neg2 b33) (neg2 b32) (neg2 b86)
  have b35 : ¬ v 35 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b33)
  have b59 : ¬ v 59 := u3x1 h.g4.c538 (neg2 b94) b35
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b120 : ¬ v 120 := u2x0 h.g5.c733 b61
  have b138 : ¬ v 138 := u3x0 h.g6.c873 (neg2 b62) b39
  have b104 : ¬ v 104 := u3x0 h.g5.c622 (neg2 b62) b39
  have b53 : ¬ v 53 := u11x0 (d1309 v h) (neg2 b62) (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b9) (neg2 b80) (neg2 b94) (neg2 b33) (neg2 b32) (neg2 b86)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b88 : ¬ v 88 := u2x0 h.g3.c483 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b137 : v 137 := u8x7 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15
  exact u3x3 h.g6.c863 (neg2 b137) (neg2 b57) b27

theorem d1311 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 74 ∨ ¬ v 9 ∨ ¬ v 80 ∨ ¬ v 94 ∨ ¬ v 57 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b39 : ¬ v 39 := u7x0 (d1308 v h) (neg2 b5) (neg2 b9) (neg2 b94) (neg2 b33) (neg2 b32) (neg2 b86)
  have b61 : v 61 := u13x0 (d1310 v h) (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b25) (neg2 b9) (neg2 b80) (neg2 b94) (neg2 b57) (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b41 : v 41 := u3x2 h.g4.c539 (neg2 b94) (neg2 b61)
  have b88 : ¬ v 88 := u3x0 h.g3.c489 (neg2 b61) b39
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b23 : ¬ v 23 := u4x1 h.g2.c304 (neg2 b19) (neg2 b37) (neg2 b41)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b55 : ¬ v 55 := u3x1 h.g4.c537 (neg2 b94) b23
  have b20 : ¬ v 20 := u4x0 h.g2.c291 (neg2 b21) (neg2 b32) (neg2 b33)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  exact u3x3 h.g3.c469 (neg2 b86) (neg2 b56) b20

theorem d1312 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 74 ∨ ¬ v 49 ∨ ¬ v 80 ∨ ¬ v 94 ∨ ¬ v 57 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b5 : ¬ v 5 := u12x0 (d1311 v h) (neg2 b13) (neg2 b19) (neg2 b74) (neg2 b9) (neg2 b80) (neg2 b94) (neg2 b57) (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b20 : ¬ v 20 := u4x0 h.g2.c291 (neg2 b21) (neg2 b32) (neg2 b33)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b54 : ¬ v 54 := u8x7 (d1123 v h) b15 b139 b122 b120 b105 b103 b137
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b17 : ¬ v 17 := u4x1 h.g1.c199 (neg2 b13) (neg2 b19) (neg2 b23)
  exact u3x3 h.g4.c536 (neg2 b94) (neg2 b53) b17

theorem d1313 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 74 ∨ ¬ v 49 ∨ ¬ v 80 ∨ ¬ v 94 ∨ ¬ v 57 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b19 : v 19 := u6x0 (d1305 v h) b97 (neg2 b80) b131 b114 (neg2 b74)
  have b13 : ¬ v 13 := u11x0 (d1312 v h) (neg2 b19) (neg2 b74) (neg2 b49) (neg2 b80) (neg2 b94) (neg2 b57) (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b53 : ¬ v 53 := u3x1 h.g2.c435 (neg2 b74) b13
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b88 : ¬ v 88 := u2x0 h.g3.c483 b53
  have b98 : ¬ v 98 := u3x0 h.g4.c569 (neg2 b54) b13
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b115 : ¬ v 115 := u3x0 h.g5.c694 (neg2 b54) b13
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b116 : ¬ v 116 := u3x0 h.g5.c702 (neg2 b79) b13
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d1314 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 1 ∨ ¬ v 74 ∨ ¬ v 9 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  exact u4x4 h.g0.c34 (neg2 b1) (neg2 b9) (neg2 b19) (neg2 b23)

theorem d1315 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 49 ∨ ¬ v 80 ∨ ¬ v 94 ∨ ¬ v 57 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b1 : v 1 := u10x0 (d1313 v h) (neg2 b74) (neg2 b49) (neg2 b80) (neg2 b94) (neg2 b57) (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b55 : ¬ v 55 := u5x0 (d1314 v h) (neg2 b1) (neg2 b74) (neg2 b9) (neg2 b94)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b21 : ¬ v 21 := u4x1 h.g2.c291 (neg2 b20) (neg2 b32) (neg2 b33)
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b90 : ¬ v 90 := u3x0 h.g3.c502 (neg2 b80) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  exact u4x4 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25) (neg2 b27)

theorem d1316 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 49 ∨ ¬ v 80 ∨ ¬ v 94 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b21 : ¬ v 21 := u4x1 h.g2.c291 (neg2 b20) (neg2 b32) (neg2 b33)
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b90 : ¬ v 90 := u3x0 h.g3.c502 (neg2 b80) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  exact u4x4 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b15) (neg2 b17)

theorem d1317 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 23 ∨ v 74 ∨ ¬ v 9 ∨ ¬ v 80 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b19 : ¬ v 19 := u4x2 h.g0.c34 (neg2 b1) (neg2 b9) (neg2 b23)
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  exact u4x4 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b31) (neg2 b32)

theorem d1318 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 97 ∨ v 131 ∨ v 114 ∨ v 1 ∨ v 74 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inl z))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d1319 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 55 ∨ ¬ v 80 ∨ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b90 : ¬ v 90 := u3x0 h.g3.c502 (neg2 b80) b21
  have b88 : ¬ v 88 := u3x0 h.g3.c486 (neg2 b55) b21
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d1320 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 80 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b96 : ¬ v 96 := u4x0 (d1289 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b74 : ¬ v 74 := u9x0 (d1315 v h) (neg2 b49) (neg2 b80) (neg2 b94) (neg2 b57) (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b56 : ¬ v 56 := u8x0 (d1316 v h) (neg2 b49) (neg2 b80) (neg2 b94) (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b1 : ¬ v 1 := u7x0 (d1317 v h) (neg2 b23) b74 (neg2 b9) (neg2 b80) (neg2 b86) (neg2 b60)
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b19 : v 19 := u7x0 (d1318 v h) b97 b131 b114 b1 b74 (neg2 b80)
  have b21 : v 21 := u4x0 (d1319 v h) (neg2 b55) (neg2 b80) b89
  have b5 : ¬ v 5 := u4x0 h.g0.c41 (neg2 b9) (neg2 b21) (neg2 b23)
  have b31 : ¬ v 31 := u4x2 h.g1.c287 (neg2 b19) (neg2 b21) (neg2 b33)
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  have b75 : ¬ v 75 := u3x0 h.g2.c446 (neg2 b60) b31
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  exact u2x2 h.g3.c449 (neg2 b76) b77

theorem d1321 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 19 ∨ v 5 ∨ v 74 ∨ ¬ v 50 ∨ ¬ v 80 ∨ ¬ v 94 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b21 : v 21 := u4x0 (d1319 v h) (neg2 b55) (neg2 b80) b89
  have b31 : ¬ v 31 := u4x2 h.g1.c287 (neg2 b19) (neg2 b21) (neg2 b33)
  have b75 : ¬ v 75 := u3x0 h.g2.c446 (neg2 b60) b31
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b88 : v 88 := u4x3 (d1223 v h) b5 (neg2 b50) (neg2 b77)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  exact u4x4 h.g1.c206 (neg2 b15) (neg2 b17) (neg2 b21) (neg2 b23)

theorem d1322 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 97 ∨ ¬ v 77 ∨ ¬ v 53 ∨ v 98 ∨ v 132 ∨ v 115 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  exact u8x8 (d1136 v h) b1 b131 b114 b97 b98 b115 b132 (neg2 b77)

theorem d1323 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 80 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u5x0 (d1320 v h) (neg2 b80) (neg2 b33) (neg2 b86) (neg2 b60)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b96 : ¬ v 96 := u4x0 (d1289 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b55 : ¬ v 55 := u10x0 (d1321 v h) (neg2 b19) b5 b74 (neg2 b50) (neg2 b80) (neg2 b94) (neg2 b33) b89 (neg2 b60)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b21 : ¬ v 21 := u4x1 h.g2.c291 (neg2 b20) (neg2 b32) (neg2 b33)
  have b31 : ¬ v 31 := u4x2 h.g1.c286 (neg2 b19) (neg2 b20) (neg2 b32)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b2) (neg2 b19) (neg2 b20)
  have b90 : ¬ v 90 := u3x0 h.g3.c502 (neg2 b80) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b75 : ¬ v 75 := u3x0 h.g2.c446 (neg2 b60) b31
  have b115 : ¬ v 115 := u3x0 h.g5.c697 (neg2 b60) b31
  have b132 : ¬ v 132 := u3x0 h.g6.c822 (neg2 b60) b31
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b35 : ¬ v 35 := u4x3 h.g1.c236 (neg2 b15) (neg2 b17) (neg2 b33)
  have b59 : ¬ v 59 := u3x1 h.g4.c538 (neg2 b94) b35
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b13 : v 13 := u8x0 (d1322 v h) b97 (neg2 b77) (neg2 b53) b98 b132 b115 b1
  have b25 : ¬ v 25 := u4x2 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b27)
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  exact u8x8 (d1136 v h) b1 b131 b114 b97 b98 b115 b132 (neg2 b77)

theorem d1324 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b49 : ¬ v 49 := u5x0 (d1320 v h) (neg2 b80) (neg2 b33) (neg2 b86) (neg2 b60)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b19 : ¬ v 19 := u5x0 (d1323 v h) (neg2 b80) (neg2 b33) (neg2 b86) (neg2 b60)
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b2) (neg2 b31) (neg2 b32)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  exact u7x7 (d1318 v h) b19 b97 b131 b114 b1 b74 (neg2 b80)

theorem d1326 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 75 ∨ ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  exact u4x4 h.g2.c376 (neg2 b31) (neg2 b32) (neg2 b37) (neg2 b38)

theorem d1327 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 75 ∨ ¬ v 50 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u4x1 (d1263 v h) (neg2 b75) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b54 : ¬ v 54 := u5x2 (d1245 v h) (neg2 b75) (neg2 b14) (neg2 b32) (neg2 b60)
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  exact u6x6 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138 b104

theorem d1328 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 50 ∨ ¬ v 31 ∨ v 19 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b62 : ¬ v 62 := u5x0 (d1326 v h) (neg2 b75) (neg2 b31) (neg2 b32) (neg2 b86)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  have b79 : ¬ v 79 := u6x0 (d1327 v h) (neg2 b75) (neg2 b50) (neg2 b33) (neg2 b86) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u4x4 h.g2.c355 (neg2 b27) (neg2 b28) (neg2 b39) (neg2 b40)

theorem d1329 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 76 ∨ ¬ v 31 ∨ v 19 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b75 : ¬ v 75 := u7x0 (d1328 v h) (neg2 b50) (neg2 b31) b19 (neg2 b33) (neg2 b86) (neg2 b60)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b7) (neg2 b32) (neg2 b34)

theorem d1330 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 31 ∨ v 19 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b27 : ¬ v 27 := u4x1 h.g2.c332 (neg2 b25) (neg2 b31) (neg2 b33)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b88 : ¬ v 88 := u3x0 h.g3.c487 (neg2 b57) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b21 : ¬ v 21 := u4x1 h.g2.c291 (neg2 b20) (neg2 b32) (neg2 b33)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b4 : ¬ v 4 := u4x0 h.g1.c157 (neg2 b8) (neg2 b32) (neg2 b34)
  have b15 : v 15 := u8x6 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b137
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  exact u4x4 h.g1.c231 (neg2 b14) (neg2 b15) (neg2 b32) (neg2 b33)

theorem d1331 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 31 ∨ v 19 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : ¬ v 74 := u6x0 (d1330 v h) (neg2 b31) b19 (neg2 b33) (neg2 b86) (neg2 b60)
  have b50 : ¬ v 50 := u7x0 (d1329 v h) b76 (neg2 b31) b19 (neg2 b33) (neg2 b86) (neg2 b60)
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  exact u2x2 h.g2.c441 (neg2 b75) b50

theorem d1333 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 77 ∨ ¬ v 31 ∨ ¬ v 57 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b2) (neg2 b31) (neg2 b32)
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b88 : v 88 := u4x3 (d1223 v h) b5 (neg2 b50) (neg2 b77)
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b25 : ¬ v 25 := u4x0 h.g2.c332 (neg2 b27) (neg2 b31) (neg2 b33)
  have b13 : ¬ v 13 := u4x0 h.g1.c227 (neg2 b15) (neg2 b31) (neg2 b33)
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  exact u8x8 (d1322 v h) b13 b97 (neg2 b77) (neg2 b53) b98 b132 b115 b1

theorem d1334 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 49 ∨ ¬ v 77 ∨ ¬ v 31 ∨ ¬ v 57 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b26 : ¬ v 26 := u4x0 h.g2.c336 (neg2 b27) (neg2 b32) (neg2 b33)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b5) (neg2 b31) (neg2 b33)
  have b100 : ¬ v 100 := u3x0 h.g4.c588 (neg2 b57) b26
  have b117 : ¬ v 117 := u3x0 h.g5.c713 (neg2 b57) b26
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  have b4 : v 4 := u7x4 (d1291 v h) b2 b117 b100 b134 (neg2 b77) (neg2 b52)
  have b3 : v 3 := u5x0 (d1230 v h) b1 (neg2 b52) (neg2 b49) (neg2 b77)
  exact u4x4 h.g1.c151 (neg2 b3) (neg2 b4) (neg2 b31) (neg2 b32)

theorem d1335 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 19 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b76 : v 76 := u6x0 (d1331 v h) (neg2 b31) b19 (neg2 b33) (neg2 b86) (neg2 b60)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b50 : ¬ v 50 := u7x0 (d1333 v h) (neg2 b77) (neg2 b31) (neg2 b57) (neg2 b33) (neg2 b32) (neg2 b86)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b88 : ¬ v 88 := u8x0 (d1334 v h) (neg2 b49) (neg2 b77) (neg2 b31) (neg2 b57) (neg2 b33) (neg2 b32) (neg2 b52)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b5) (neg2 b31) (neg2 b33)
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b4 : v 4 := u7x4 (d1291 v h) b2 b117 b100 b134 (neg2 b77) (neg2 b52)
  have b3 : v 3 := u5x0 (d1230 v h) b1 (neg2 b52) (neg2 b49) (neg2 b77)
  exact u4x4 h.g1.c151 (neg2 b3) (neg2 b4) (neg2 b31) (neg2 b32)

theorem d1336 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 121 ∨ v 138 ∨ v 104 ∨ ¬ v 5 ∨ ¬ v 79 ∨ ¬ v 9 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  exact u4x4 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b15) (neg2 b17)

theorem d1337 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 1 ∨ ¬ v 90 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b45 : v 45 := u3x2 h.g3.c506 (neg2 b90) (neg2 b84)
  have b43 : v 43 := u3x2 h.g3.c456 (neg2 b76) (neg2 b84)
  exact u4x4 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43) (neg2 b45)

theorem d1338 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 94 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : ¬ v 44 := u4x2 h.g2.c396 (neg2 b32) (neg2 b33) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g0.c101 (neg2 b5) (neg2 b9) (neg2 b45)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b63 : ¬ v 63 := u3x1 h.g4.c540 (neg2 b94) b47
  exact u2x2 h.g2.c428 b63 b64

theorem d1339 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 133 ∨ v 65 ∨ ¬ v 1 ∨ v 15 ∨ v 121 ∨ v 138 ∨ v 104 ∨ v 116 ∨ v 103 ∨ ¬ v 5 ∨ ¬ v 79 ∨ v 132 ∨ v 115 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b131 : ¬ v 131 := u2x0 h.g6.c808 b63
  have b137 : ¬ v 137 := u2x0 h.g6.c858 b63
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b120 : v 120 := u8x4 (d1082 v h) (neg2 b79) b121 b138 b104 b103 b15 b137
  have b66 : v 66 := u3x1 h.g2.c429 b65 b67
  have b27 : v 27 := u3x2 h.g5.c738 (neg2 b120) (neg2 b57)
  have b114 : v 114 := u4x1 h.g5.c682 (neg2 b66) b115 b116
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  exact u3x3 h.g5.c688 (neg2 b114) (neg2 b57) b25

theorem d1340 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 105 ∨ v 99 ∨ ¬ v 76 ∨ ¬ v 49 ∨ v 132 ∨ v 115 ∨ ¬ v 94 ∨ ¬ v 57 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b33)
  have b39 : ¬ v 39 := u7x0 (d1308 v h) (neg2 b5) (neg2 b9) (neg2 b94) (neg2 b33) (neg2 b32) (neg2 b86)
  have b100 : ¬ v 100 := u3x0 h.g4.c584 (neg2 b49) b2
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  have b4 : v 4 := u7x4 (d1291 v h) b2 b117 b100 b134 (neg2 b77) (neg2 b52)
  have b59 : ¬ v 59 := u3x1 h.g4.c538 (neg2 b94) b35
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b6 : ¬ v 6 := u4x1 h.g1.c156 (neg2 b4) (neg2 b32) (neg2 b33)
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b53 : ¬ v 53 := u8x0 (d1336 v h) b121 b138 b104 (neg2 b5) (neg2 b79) (neg2 b9) (neg2 b94)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b98 : ¬ v 98 := u5x0 (d1256 v h) (neg2 b14) (neg2 b54) (neg2 b4) (neg2 b52)
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b1 : v 1 := u6x0 (d1154 v h) (neg2 b49) b98 b115 b132 (neg2 b77)
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b84 : ¬ v 84 := u4x0 (d1337 v h) (neg2 b1) (neg2 b90) (neg2 b76)
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b45 : ¬ v 45 := u7x0 (d1338 v h) (neg2 b5) (neg2 b9) (neg2 b94) (neg2 b33) (neg2 b32) (neg2 b86)
  have b63 : v 63 := u15x0 (d1339 v h) b133 b65 (neg2 b1) b15 b121 b138 b104 b116 b103 (neg2 b5) (neg2 b79) b132 b115 (neg2 b57)
  have b120 : ¬ v 120 := u3x0 h.g5.c740 (neg2 b63) b45
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  have b137 : v 137 := u8x6 (d1123 v h) b15 b139 b122 b120 b105 b103 (neg2 b54)
  have b43 : ¬ v 43 := u4x2 h.g0.c94 (neg2 b1) (neg2 b9) (neg2 b47)
  have b27 : v 27 := u3x2 h.g6.c863 (neg2 b137) (neg2 b57)
  have b114 : ¬ v 114 := u3x0 h.g5.c690 (neg2 b63) b43
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b67 : v 67 := u3x2 h.g2.c429 b65 b66
  exact u4x4 h.g6.c807 (neg2 b67) b131 b132 b133

theorem d1341 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 49 ∨ v 31 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b96 : ¬ v 96 := u4x0 (d1289 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b132 : ¬ v 132 := u3x0 h.g6.c822 (neg2 b60) b31
  have b115 : ¬ v 115 := u3x0 h.g5.c697 (neg2 b60) b31
  have b75 : ¬ v 75 := u3x0 h.g2.c446 (neg2 b60) b31
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b90 : ¬ v 90 := u12x0 (d1340 v h) b105 b99 (neg2 b76) (neg2 b49) b132 b115 (neg2 b94) (neg2 b57) (neg2 b33) (neg2 b32) (neg2 b86)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b26 : ¬ v 26 := u4x0 h.g2.c336 (neg2 b27) (neg2 b32) (neg2 b33)
  have b28 : ¬ v 28 := u9x0 (d1275 v h) b93 (neg2 b77) (neg2 b88) b75 (neg2 b27) (neg2 b33) (neg2 b86) (neg2 b60)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b45 : ¬ v 45 := u7x0 (d1338 v h) (neg2 b5) (neg2 b9) (neg2 b94) (neg2 b33) (neg2 b32) (neg2 b86)
  have b100 : ¬ v 100 := u3x0 h.g4.c588 (neg2 b57) b26
  have b117 : ¬ v 117 := u3x0 h.g5.c713 (neg2 b57) b26
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  have b91 : ¬ v 91 := u3x0 h.g3.c512 (neg2 b57) b28
  have b4 : v 4 := u7x4 (d1291 v h) b2 b117 b100 b134 (neg2 b77) (neg2 b52)
  have b63 : ¬ v 63 := u3x1 h.g3.c490 (neg2 b88) b45
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b44 : ¬ v 44 := u5x1 (d1269 v h) (neg2 b92) (neg2 b64) (neg2 b4) (neg2 b52)
  exact u3x3 h.g3.c473 (neg2 b86) (neg2 b64) b44

theorem d1342 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 4 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d1343 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 4 ∨ v 138 ∨ v 121 ∨ v 104 ∨ v 103 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b15 : v 15 := u8x6 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b137
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  exact u4x4 h.g1.c231 (neg2 b14) (neg2 b15) (neg2 b32) (neg2 b33)

theorem d1344 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 5 ∨ v 138 ∨ v 121 ∨ v 104 ∨ ¬ v 34 ∨ ¬ v 92 ∨ ¬ v 9 ∨ ¬ v 94 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b4 : ¬ v 4 := u4x0 h.g1.c157 (neg2 b8) (neg2 b32) (neg2 b34)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b53 : ¬ v 53 := u8x0 (d1336 v h) b121 b138 b104 (neg2 b5) (neg2 b79) (neg2 b9) (neg2 b94)
  have b16 : ¬ v 16 := u4x1 h.g1.c232 (neg2 b14) (neg2 b32) (neg2 b34)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  exact u3x3 h.g3.c519 (neg2 b92) (neg2 b54) b16

theorem d1345 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 19 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : ¬ v 31 := u5x0 (d1335 v h) b19 (neg2 b33) (neg2 b86) (neg2 b60)
  have b75 : ¬ v 75 := u3x0 h.g2.c446 (neg2 b60) b31
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b96 : ¬ v 96 := u4x0 (d1289 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b76 : ¬ v 76 := u6x0 (d1341 v h) (neg2 b49) b31 (neg2 b33) (neg2 b86) (neg2 b60)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b21 : ¬ v 21 := u4x1 h.g2.c291 (neg2 b20) (neg2 b32) (neg2 b33)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b4 : ¬ v 4 := u4x0 h.g1.c157 (neg2 b8) (neg2 b32) (neg2 b34)
  have b5 : v 5 := u11x0 (d1343 v h) b4 b138 b121 b104 b103 (neg2 b49) (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b39 : ¬ v 39 := u7x0 (d1308 v h) (neg2 b5) (neg2 b9) (neg2 b94) (neg2 b33) (neg2 b32) (neg2 b86)
  have b79 : ¬ v 79 := u11x0 (d1344 v h) (neg2 b5) b138 b121 b104 (neg2 b34) (neg2 b92) (neg2 b9) (neg2 b94) (neg2 b32) (neg2 b86)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b61 : ¬ v 61 := u3x1 h.g3.c489 (neg2 b88) b39
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  exact u4x4 h.g2.c382 (neg2 b32) (neg2 b34) (neg2 b38) (neg2 b40)

theorem d1346 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b31 : ¬ v 31 := u5x0 (d1335 v h) b19 (neg2 b33) (neg2 b86) (neg2 b60)
  have b75 : ¬ v 75 := u3x0 h.g2.c446 (neg2 b60) b31
  have b49 : ¬ v 49 := u5x0 (d1345 v h) b19 (neg2 b33) (neg2 b86) (neg2 b60)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b88 : v 88 := u4x3 (d1223 v h) b5 (neg2 b50) (neg2 b77)
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b91 : ¬ v 91 := u9x0 (d1279 v h) (neg2 b88) b122 b105 b121 b104 b139 b138 (neg2 b33)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b7) (neg2 b32) (neg2 b34)

theorem d1347 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 49 ∨ v 5 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b77 : ¬ v 77 := u4x2 (d1223 v h) b5 (neg2 b50) b88
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b75 : ¬ v 75 := u6x1 (d1327 v h) (neg2 b79) (neg2 b50) (neg2 b33) (neg2 b86) (neg2 b60)
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d1348 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 88 ∨ ¬ v 19 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u4x1 h.g1.c287 (neg2 b19) (neg2 b31) (neg2 b33)
  have b20 : ¬ v 20 := u4x1 h.g1.c286 (neg2 b19) (neg2 b31) (neg2 b32)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  exact u2x2 h.g2.c424 b55 b56

theorem d1349 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 5 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u4x0 (d1346 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b88 : v 88 := u6x0 (d1347 v h) b49 b5 (neg2 b33) (neg2 b86) (neg2 b60)
  have b31 : ¬ v 31 := u6x0 (d1348 v h) (neg2 b88) (neg2 b19) (neg2 b33) (neg2 b32) (neg2 b86)
  have b75 : ¬ v 75 := u3x0 h.g2.c446 (neg2 b60) b31
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b91 : ¬ v 91 := u9x0 (d1279 v h) (neg2 b88) b122 b105 b121 b104 b139 b138 (neg2 b33)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b7) (neg2 b32) (neg2 b34)

theorem d1351 (v : Nat → Prop) (h : Inputs v) : v 121 ∨ v 104 ∨ v 138 ∨ ¬ v 34 ∨ ¬ v 74 ∨ ¬ v 49 ∨ v 5 ∨ v 93 ∨ ¬ v 57 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : ¬ v 121 := fun z => rejected (Or.inl z)
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b4 : v 4 := u11x1 (d1343 v h) b5 b138 b121 b104 b103 (neg2 b49) (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b15 : v 15 := u8x6 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b137
  have b8 : ¬ v 8 := u4x1 h.g1.c157 (neg2 b4) (neg2 b32) (neg2 b34)
  have b14 : ¬ v 14 := u4x0 h.g1.c231 (neg2 b15) (neg2 b32) (neg2 b33)
  have b92 : ¬ v 92 := u3x0 h.g3.c518 (neg2 b52) b8
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b53 : v 53 := u2x0 h.g2.c423 b54
  exact u4x4 (d1271 v h) (neg2 b91) (neg2 b74) (neg2 b53) (neg2 b57)

theorem d1352 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 34 ∨ ¬ v 74 ∨ ¬ v 79 ∨ v 93 ∨ ¬ v 57 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b6 : v 6 := u3x2 h.g5.c743 (neg2 b121) (neg2 b52)
  have b4 : ¬ v 4 := u4x0 h.g1.c156 (neg2 b6) (neg2 b32) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g1.c160 (neg2 b6) (neg2 b33) (neg2 b34)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b92 : ¬ v 92 := u3x0 h.g3.c518 (neg2 b52) b8
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b54 : ¬ v 54 := u3x1 h.g5.c744 (neg2 b121) b15
  have b53 : ¬ v 53 := u4x2 (d1271 v h) (neg2 b91) (neg2 b74) (neg2 b57)
  exact u2x2 h.g2.c423 b53 b54

theorem d1353 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 34 ∨ ¬ v 74 ∨ ¬ v 79 ∨ v 93 ∨ ¬ v 57 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b6 : v 6 := u3x2 h.g5.c618 (neg2 b104) (neg2 b52)
  have b4 : ¬ v 4 := u4x0 h.g1.c156 (neg2 b6) (neg2 b32) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g1.c160 (neg2 b6) (neg2 b33) (neg2 b34)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b92 : ¬ v 92 := u3x0 h.g3.c518 (neg2 b52) b8
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b54 : ¬ v 54 := u3x1 h.g5.c619 (neg2 b104) b15
  have b53 : ¬ v 53 := u4x2 (d1271 v h) (neg2 b91) (neg2 b74) (neg2 b57)
  exact u2x2 h.g2.c423 b53 b54

theorem d1354 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 74 ∨ ¬ v 49 ∨ v 5 ∨ v 93 ∨ ¬ v 57 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b121 : ¬ v 121 := u9x0 (d1352 v h) (neg2 b34) (neg2 b74) (neg2 b79) b93 (neg2 b57) (neg2 b33) (neg2 b32) (neg2 b86)
  have b104 : ¬ v 104 := u9x0 (d1353 v h) (neg2 b34) (neg2 b74) (neg2 b79) b93 (neg2 b57) (neg2 b33) (neg2 b32) (neg2 b86)
  have b138 : v 138 := u13x2 (d1351 v h) b121 b104 (neg2 b34) (neg2 b74) (neg2 b49) b5 b93 (neg2 b57) (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b6 : v 6 := u3x2 h.g6.c868 (neg2 b138) (neg2 b52)
  have b4 : ¬ v 4 := u4x0 h.g1.c156 (neg2 b6) (neg2 b32) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g1.c160 (neg2 b6) (neg2 b33) (neg2 b34)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b92 : ¬ v 92 := u3x0 h.g3.c518 (neg2 b52) b8
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b54 : ¬ v 54 := u3x1 h.g6.c869 (neg2 b138) b15
  have b53 : ¬ v 53 := u4x2 (d1271 v h) (neg2 b91) (neg2 b74) (neg2 b57)
  exact u2x2 h.g2.c423 b53 b54

theorem d1355 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 79 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 33 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b15 : ¬ v 15 := u4x1 h.g1.c231 (neg2 b14) (neg2 b32) (neg2 b33)
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d1356 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 5 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b49 : v 49 := u5x0 (d1349 v h) b5 (neg2 b33) (neg2 b86) (neg2 b60)
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b54 : ¬ v 54 := u8x0 (d1355 v h) (neg2 b79) b103 b120 b137 (neg2 b33) (neg2 b32) (neg2 b86)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b34 : ¬ v 34 := u10x0 (d1354 v h) (neg2 b74) (neg2 b49) b5 b93 (neg2 b57) (neg2 b33) b89 (neg2 b32) (neg2 b86)
  have b91 : ¬ v 91 := u4x0 (d1271 v h) (neg2 b74) (neg2 b53) (neg2 b57)
  have b92 : ¬ v 92 := u3x0 h.g3.c521 (neg2 b60) b34
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d1357 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b49 : v 49 := u5x0 (d1349 v h) b5 (neg2 b33) (neg2 b86) (neg2 b60)
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : ¬ v 74 := u5x0 (d1356 v h) b5 (neg2 b33) (neg2 b86) (neg2 b60)
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  exact u6x6 (d1327 v h) (neg2 b79) (neg2 b75) (neg2 b50) (neg2 b33) (neg2 b86) (neg2 b60)

theorem d1358 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 79 ∨ ¬ v 74 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b96 : ¬ v 96 := u4x0 (d1289 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b5 : v 5 := u4x0 (d1357 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b121 : ¬ v 121 := u9x0 (d1352 v h) (neg2 b34) (neg2 b74) (neg2 b79) b93 (neg2 b57) (neg2 b33) (neg2 b32) (neg2 b86)
  have b104 : ¬ v 104 := u9x0 (d1353 v h) (neg2 b34) (neg2 b74) (neg2 b79) b93 (neg2 b57) (neg2 b33) (neg2 b32) (neg2 b86)
  have b6 : ¬ v 6 := u4x0 h.g1.c160 (neg2 b8) (neg2 b33) (neg2 b34)
  have b138 : v 138 := u11x2 (d1344 v h) (neg2 b79) (neg2 b5) b121 b104 (neg2 b34) (neg2 b92) (neg2 b9) (neg2 b94) (neg2 b32) (neg2 b86)
  exact u3x3 h.g6.c868 (neg2 b138) (neg2 b52) b6

theorem d1359 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 74 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b96 : ¬ v 96 := u4x0 (d1289 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b5 : v 5 := u4x0 (d1357 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b35 : ¬ v 35 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b33)
  have b59 : ¬ v 59 := u3x1 h.g4.c538 (neg2 b94) b35
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b92 : ¬ v 92 := u6x0 (d1358 v h) (neg2 b79) (neg2 b74) (neg2 b33) (neg2 b86) (neg2 b60)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b53 : ¬ v 53 := u4x2 (d1271 v h) (neg2 b91) (neg2 b74) (neg2 b57)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b27 : ¬ v 27 := u4x2 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b28)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  exact u8x8 (d1355 v h) (neg2 b54) (neg2 b79) b103 b120 b137 (neg2 b33) (neg2 b32) (neg2 b86)

theorem d1360 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b96 : ¬ v 96 := u4x0 (d1289 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b58 : ¬ v 58 := u4x0 (d1307 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b5 : v 5 := u4x0 (d1357 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b39 : ¬ v 39 := u7x0 (d1308 v h) (neg2 b5) (neg2 b9) (neg2 b94) (neg2 b33) (neg2 b32) (neg2 b86)
  have b80 : ¬ v 80 := u4x0 (d1324 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b79 : ¬ v 79 := u5x0 (d1359 v h) (neg2 b74) (neg2 b33) (neg2 b86) (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b61 : ¬ v 61 := u3x1 h.g3.c489 (neg2 b88) b39
  have b91 : ¬ v 91 := u4x0 (d1271 v h) (neg2 b74) (neg2 b53) (neg2 b57)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  exact u4x4 h.g2.c382 (neg2 b32) (neg2 b34) (neg2 b38) (neg2 b40)

theorem d1361 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b5 : v 5 := u4x0 (d1357 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b50 : ¬ v 50 := u3x1 h.g3.c467 (neg2 b86) b2
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b74 : ¬ v 74 := u4x0 (d1360 v h) (neg2 b33) (neg2 b86) (neg2 b60)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b31 : v 31 := u6x2 (d1341 v h) (neg2 b76) (neg2 b49) (neg2 b33) (neg2 b86) (neg2 b60)
  have b4 : v 4 := u4x1 (d1293 v h) b2 (neg2 b77) (neg2 b86)
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b5) (neg2 b31) (neg2 b33)
  have b3 : ¬ v 3 := u4x0 h.g1.c151 (neg2 b4) (neg2 b31) (neg2 b32)
  exact u5x5 (d1230 v h) b3 b1 (neg2 b52) (neg2 b49) (neg2 b77)

theorem d1362 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 4 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  exact u4x4 h.g1.c157 (neg2 b4) (neg2 b8) (neg2 b32) (neg2 b34)

theorem d1363 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 7 ∨ ¬ v 91 ∨ ¬ v 88 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b27) (neg2 b28)

theorem d1364 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 4 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u4x4 h.g1.c158 (neg2 b4) (neg2 b10) (neg2 b32) (neg2 b35)

theorem d1365 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 1 ∨ ¬ v 31 ∨ ¬ v 5 ∨ ¬ v 76 ∨ v 89 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b26 : ¬ v 26 := u4x1 h.g2.c331 (neg2 b25) (neg2 b31) (neg2 b32)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25)
  have b58 : ¬ v 58 := u3x1 h.g3.c470 (neg2 b86) b26
  have b57 : ¬ v 57 := u4x1 (d1254 v h) b27 (neg2 b81) b89
  exact u2x2 h.g2.c425 b57 b58

theorem d1366 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 88 ∨ ¬ v 57 ∨ ¬ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u5x5 (d1363 v h) (neg2 b57) (neg2 b7) (neg2 b91) (neg2 b88) (neg2 b5)

theorem d1367 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 9 ∨ ¬ v 94 ∨ ¬ v 1 ∨ ¬ v 31 ∨ v 74 ∨ ¬ v 76 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b23 : ¬ v 23 := u7x1 (d1317 v h) (neg2 b1) b74 (neg2 b9) (neg2 b80) (neg2 b86) (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g1.c286 (neg2 b19) (neg2 b31) (neg2 b32)
  have b55 : ¬ v 55 := u3x1 h.g4.c537 (neg2 b94) b23
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  exact u2x2 h.g2.c424 b55 b56

theorem d1368 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 4 ∨ ¬ v 49 ∨ ¬ v 5 ∨ v 74 ∨ ¬ v 76 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b95 : ¬ v 95 := u4x0 (d1364 v h) (neg2 b4) (neg2 b86) (neg2 b60)
  have b92 : ¬ v 92 := u4x0 (d1362 v h) (neg2 b4) (neg2 b86) (neg2 b60)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b3 : ¬ v 3 := u4x0 h.g1.c151 (neg2 b4) (neg2 b31) (neg2 b32)
  have b1 : v 1 := u5x1 (d1230 v h) b3 (neg2 b52) (neg2 b49) (neg2 b77)
  have b81 : ¬ v 81 := u8x0 (d1365 v h) (neg2 b1) (neg2 b31) (neg2 b5) (neg2 b76) b89 (neg2 b32) (neg2 b86)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b80 : ¬ v 80 := u9x0 (d1367 v h) (neg2 b9) (neg2 b94) (neg2 b1) (neg2 b31) b74 (neg2 b76) (neg2 b86) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b88 : ¬ v 88 := u5x1 (d1366 v h) (neg2 b91) (neg2 b57) (neg2 b49) (neg2 b5)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b17 : ¬ v 17 := u4x3 h.g0.c19 (neg2 b1) (neg2 b9) (neg2 b13)
  have b14 : ¬ v 14 := u4x1 h.g1.c226 (neg2 b13) (neg2 b31) (neg2 b32)
  have b53 : ¬ v 53 := u3x1 h.g4.c536 (neg2 b94) b17
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  exact u2x2 h.g2.c423 b53 b54

theorem d1369 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 120 ∨ v 103 ∨ v 137 ∨ ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 94 ∨ v 105 ∨ ¬ v 5 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b84 : ¬ v 84 := u4x0 (d1337 v h) (neg2 b1) (neg2 b90) (neg2 b76)
  have b17 : ¬ v 17 := u4x3 h.g0.c19 (neg2 b1) (neg2 b9) (neg2 b13)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b53 : ¬ v 53 := u3x1 h.g4.c536 (neg2 b94) b17
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b54 : v 54 := u2x1 h.g2.c423 b53
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d1370 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 94 ∨ v 105 ∨ ¬ v 4 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 76 ∨ v 89 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b88 : ¬ v 88 := u5x1 (d1366 v h) (neg2 b91) (neg2 b57) (neg2 b49) (neg2 b5)
  have b27 : ¬ v 27 := u4x2 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b28)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b1 : ¬ v 1 := u10x0 (d1369 v h) b120 b103 b137 (neg2 b90) (neg2 b9) (neg2 b94) b105 (neg2 b5) (neg2 b76)
  have b3 : v 3 := u5x0 (d1230 v h) b1 (neg2 b52) (neg2 b49) (neg2 b77)
  have b14 : ¬ v 14 := u4x3 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  exact u4x4 h.g0.c28 (neg2 b7) (neg2 b9) (neg2 b16) (neg2 b17)

theorem d1371 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 80 ∨ ¬ v 9 ∨ ¬ v 94 ∨ ¬ v 5 ∨ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b21 : v 21 := u4x0 (d1319 v h) (neg2 b55) (neg2 b80) b89
  exact u4x4 h.g0.c41 (neg2 b5) (neg2 b9) (neg2 b21) (neg2 b23)

theorem d1372 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 105 ∨ v 92 ∨ ¬ v 4 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 76 ∨ v 138 ∨ v 121 ∨ v 89 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b91 : ¬ v 91 := u9x0 (d1370 v h) (neg2 b94) b105 (neg2 b4) (neg2 b49) (neg2 b5) (neg2 b76) b89 (neg2 b86)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b55 : ¬ v 55 := u6x0 (d1371 v h) (neg2 b80) (neg2 b9) (neg2 b94) (neg2 b5) b89
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b3 : ¬ v 3 := u4x0 h.g0.c121 (neg2 b4) (neg2 b19) (neg2 b20)
  have b1 : v 1 := u5x1 (d1230 v h) b3 (neg2 b52) (neg2 b49) (neg2 b77)
  have b84 : ¬ v 84 := u4x3 (d1140 v h) (neg2 b93) (neg2 b1) (neg2 b76)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b90 : ¬ v 90 := u3x0 h.g3.c502 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  exact u4x4 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b15) (neg2 b17)

theorem d1373 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 25 ∨ ¬ v 81 ∨ ¬ v 4 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 77 ∨ v 89 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  have b28 : v 28 := u3x2 h.g4.c528 (neg2 b93) (neg2 b81)
  have b27 : ¬ v 27 := u4x2 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b28)
  have b1 : ¬ v 1 := u4x0 h.g0.c48 (neg2 b7) (neg2 b25) (neg2 b28)
  have b57 : ¬ v 57 := u4x1 (d1254 v h) b27 (neg2 b81) b89
  have b3 : v 3 := u5x0 (d1230 v h) b1 (neg2 b52) (neg2 b49) (neg2 b77)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b26 : ¬ v 26 := u4x3 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b25)
  exact u3x3 h.g3.c470 (neg2 b86) (neg2 b58) b26

theorem d1374 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 7 ∨ ¬ v 91 ∨ ¬ v 81 ∨ ¬ v 5 ∨ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u4x0 (d1254 v h) (neg2 b57) (neg2 b81) b89
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b27) (neg2 b28)

theorem d1375 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 49 ∨ ¬ v 5 ∨ v 74 ∨ ¬ v 76 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b92 : ¬ v 92 := u4x0 (d1362 v h) (neg2 b4) (neg2 b86) (neg2 b60)
  have b95 : ¬ v 95 := u4x0 (d1364 v h) (neg2 b4) (neg2 b86) (neg2 b60)
  have b31 : ¬ v 31 := u8x0 (d1368 v h) (neg2 b4) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86) (neg2 b60)
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b94 : ¬ v 94 := u11x0 (d1372 v h) b105 b92 (neg2 b4) (neg2 b49) (neg2 b5) (neg2 b76) b138 b121 b89 (neg2 b86)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b93 : ¬ v 93 := u9x0 (d1373 v h) (neg2 b25) (neg2 b81) (neg2 b4) (neg2 b49) (neg2 b5) (neg2 b77) b89 (neg2 b86)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b57 : ¬ v 57 := u6x0 (d1374 v h) (neg2 b7) (neg2 b91) (neg2 b81) (neg2 b5) b89
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b3 : ¬ v 3 := u4x0 h.g0.c136 (neg2 b4) (neg2 b25) (neg2 b26)
  have b1 : v 1 := u5x1 (d1230 v h) b3 (neg2 b52) (neg2 b49) (neg2 b77)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b25)
  have b90 : ¬ v 90 := u3x0 h.g3.c503 (neg2 b81) b27
  have b139 : ¬ v 139 := u3x0 h.g6.c879 (neg2 b81) b27
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  exact u4x4 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b15) (neg2 b16)

theorem d1376 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 7 ∨ v 104 ∨ ¬ v 91 ∨ v 27 ∨ ¬ v 5 ∨ v 138 ∨ v 121 ∨ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u3x0 h.g3.c503 (neg2 b81) b27
  have b139 : ¬ v 139 := u3x0 h.g6.c879 (neg2 b81) b27
  have b105 : ¬ v 105 := u3x0 h.g5.c629 (neg2 b81) b27
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  exact u4x4 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b15) (neg2 b16)

theorem d1377 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 93 ∨ v 4 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 76 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b92 : ¬ v 92 := u5x0 (d1301 v h) (neg2 b26) (neg2 b58) (neg2 b32) (neg2 b60)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b34 : ¬ v 34 := u4x3 h.g0.c67 (neg2 b2) (neg2 b7) (neg2 b32)
  have b59 : ¬ v 59 := u3x1 h.g3.c513 (neg2 b91) b34
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b81 : ¬ v 81 := u9x0 (d1376 v h) (neg2 b7) b104 (neg2 b91) b27 (neg2 b5) b138 b121 b89
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  have b62 : ¬ v 62 := u5x0 (d1303 v h) (neg2 b35) (neg2 b95) (neg2 b32) (neg2 b86)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b115 : ¬ v 115 := u2x0 h.g5.c691 b62
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  have b39 : ¬ v 39 := u4x2 h.g0.c85 (neg2 b5) (neg2 b7) (neg2 b40)
  have b88 : ¬ v 88 := u3x0 h.g3.c489 (neg2 b61) b39
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b1 : ¬ v 1 := u4x0 h.g0.c16 (neg2 b2) (neg2 b13) (neg2 b14)
  have b31 : ¬ v 31 := u4x2 h.g1.c226 (neg2 b13) (neg2 b14) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b132 : ¬ v 132 := u3x0 h.g6.c822 (neg2 b60) b31
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  exact u8x8 (d1136 v h) b1 b131 b114 b97 b98 b115 b132 (neg2 b77)

theorem d1378 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 57 ∨ ¬ v 2 ∨ v 4 ∨ ¬ v 49 ∨ ¬ v 5 ∨ v 138 ∨ v 121 ∨ v 33 ∨ v 89 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u4x2 (d1254 v h) b27 (neg2 b57) b89
  have b88 : ¬ v 88 := u3x0 h.g3.c487 (neg2 b57) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b104 : v 104 := u8x3 (d1082 v h) (neg2 b79) b121 b138 b120 b103 b15 b137
  have b54 : ¬ v 54 := u8x7 (d1123 v h) b15 b139 b122 b120 b105 b103 b137
  have b58 : ¬ v 58 := u3x1 h.g5.c621 (neg2 b104) b27
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  exact u4x4 h.g0.c23 (neg2 b2) (neg2 b9) (neg2 b14) (neg2 b17)

theorem d1379 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 88 ∨ ¬ v 90 ∨ ¬ v 9 ∨ v 95 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b45 : v 45 := u3x2 h.g3.c506 (neg2 b90) (neg2 b84)
  have b64 : ¬ v 64 := u6x0 (d1152 v h) (neg2 b2) (neg2 b5) (neg2 b86) b88 (neg2 b84)
  have b47 : ¬ v 47 := u4x3 h.g0.c101 (neg2 b5) (neg2 b9) (neg2 b45)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  exact u4x4 (d1142 v h) b47 b95 (neg2 b63) (neg2 b84)

theorem d1380 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 9 ∨ ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : ¬ v 38 := u4x2 h.g0.c81 (neg2 b2) (neg2 b5) (neg2 b39)
  have b41 : ¬ v 41 := u4x3 h.g0.c86 (neg2 b5) (neg2 b9) (neg2 b39)
  have b62 : ¬ v 62 := u3x1 h.g3.c472 (neg2 b86) b38
  have b61 : ¬ v 61 := u3x1 h.g4.c539 (neg2 b94) b41
  exact u2x2 h.g2.c427 b61 b62

theorem d1381 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 94 ∨ v 95 ∨ v 134 ∨ v 117 ∨ v 100 ∨ ¬ v 2 ∨ v 4 ∨ ¬ v 5 ∨ v 33 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b39 : ¬ v 39 := u6x0 (d1380 v h) (neg2 b9) (neg2 b94) (neg2 b2) (neg2 b5) (neg2 b86)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b17 : ¬ v 17 := u4x3 h.g0.c23 (neg2 b2) (neg2 b9) (neg2 b14)
  have b136 : v 136 := u8x6 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b102
  have b53 : ¬ v 53 := u3x1 h.g4.c536 (neg2 b94) b17
  have b84 : v 84 := u2x1 h.g6.c849 (neg2 b136)
  have b88 : ¬ v 88 := u2x0 h.g3.c483 b53
  exact u8x8 (d1379 v h) (neg2 b84) b88 (neg2 b90) (neg2 b9) b95 (neg2 b2) (neg2 b5) (neg2 b86)

theorem d1382 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 57 ∨ v 93 ∨ ¬ v 2 ∨ v 4 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b27 : v 27 := u11x0 (d1378 v h) (neg2 b57) (neg2 b2) b4 (neg2 b49) (neg2 b5) b138 b121 b33 b89 (neg2 b86)
  have b26 : ¬ v 26 := u4x2 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b27)
  have b58 : ¬ v 58 := u3x1 h.g3.c470 (neg2 b86) b26
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  have b117 : ¬ v 117 := u3x0 h.g5.c713 (neg2 b57) b26
  have b100 : ¬ v 100 := u3x0 h.g4.c588 (neg2 b57) b26
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b39 : ¬ v 39 := u6x0 (d1380 v h) (neg2 b9) (neg2 b94) (neg2 b2) (neg2 b5) (neg2 b86)
  have b90 : ¬ v 90 := u12x0 (d1381 v h) (neg2 b9) (neg2 b94) b95 b134 b117 b100 (neg2 b2) b4 (neg2 b5) b33 (neg2 b86)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b91 : ¬ v 91 := u5x0 (d1366 v h) (neg2 b88) (neg2 b57) (neg2 b49) (neg2 b5)
  have b61 : ¬ v 61 := u3x1 h.g3.c489 (neg2 b88) b39
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  exact u4x4 h.g2.c382 (neg2 b32) (neg2 b34) (neg2 b38) (neg2 b40)

theorem d1383 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ v 4 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 76 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b57 : v 57 := u8x0 (d1377 v h) b93 b4 (neg2 b49) (neg2 b5) (neg2 b76) (neg2 b86) (neg2 b60)
  have b27 : v 27 := u11x0 (d1378 v h) (neg2 b57) (neg2 b2) b4 (neg2 b49) (neg2 b5) b138 b121 b33 b89 (neg2 b86)
  have b26 : ¬ v 26 := u4x2 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b27)
  have b58 : ¬ v 58 := u3x1 h.g3.c470 (neg2 b86) b26
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b94 : ¬ v 94 := u9x0 (d1382 v h) (neg2 b57) b93 (neg2 b2) b4 (neg2 b49) (neg2 b5) (neg2 b86) (neg2 b60)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  exact u6x6 (d1252 v h) b26 (neg2 b81) b136 (neg2 b57) b4 (neg2 b52)

theorem d1384 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 80 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 77 ∨ v 89 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : v 9 := u3x2 h.g4.c550 (neg2 b96) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c553 (neg2 b96) (neg2 b80)
  have b21 : ¬ v 21 := u4x2 h.g0.c41 (neg2 b5) (neg2 b9) (neg2 b23)
  have b20 : ¬ v 20 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b23)
  have b55 : ¬ v 55 := u4x1 (d1319 v h) b21 (neg2 b80) b89
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  exact u2x2 h.g2.c424 b55 b56

theorem d1385 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 102 ∨ ¬ v 80 ∨ ¬ v 2 ∨ v 4 ∨ ¬ v 5 ∨ v 89 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u4x0 (d1319 v h) (neg2 b55) (neg2 b80) b89
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b119 : ¬ v 119 := u3x0 h.g5.c728 (neg2 b80) b20
  have b136 : ¬ v 136 := u3x0 h.g6.c853 (neg2 b80) b20
  have b100 : ¬ v 100 := u3x0 h.g4.c587 (neg2 b55) b20
  have b117 : ¬ v 117 := u3x0 h.g5.c712 (neg2 b55) b20
  have b134 : ¬ v 134 := u3x0 h.g6.c837 (neg2 b55) b20
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d1386 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 88 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 5 ∨ ¬ v 76 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  have b37 : v 37 := u3x2 h.g3.c455 (neg2 b76) (neg2 b83)
  have b40 : v 40 := u3x2 h.g4.c530 (neg2 b93) (neg2 b83)
  have b38 : ¬ v 38 := u4x3 h.g2.c301 (neg2 b19) (neg2 b20) (neg2 b37)
  have b39 : ¬ v 39 := u4x2 h.g0.c85 (neg2 b5) (neg2 b7) (neg2 b40)
  have b62 : ¬ v 62 := u3x1 h.g3.c472 (neg2 b86) b38
  have b61 : ¬ v 61 := u3x1 h.g3.c489 (neg2 b88) b39
  exact u2x2 h.g2.c427 b61 b62

theorem d1387 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 5 ∨ v 74 ∨ ¬ v 76 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b4 : ¬ v 4 := u7x0 (d1375 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86) (neg2 b60)
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b93 : v 93 := u7x0 (d1383 v h) b4 (neg2 b49) (neg2 b5) (neg2 b76) (neg2 b86) (neg2 b60)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  have b34 : ¬ v 34 := u4x3 h.g0.c67 (neg2 b2) (neg2 b7) (neg2 b32)
  have b82 : ¬ v 82 := u3x1 h.g4.c529 (neg2 b93) b34
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b55 : ¬ v 55 := u8x0 (d1385 v h) b102 (neg2 b80) (neg2 b2) b4 (neg2 b5) b89 (neg2 b52)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b90 : ¬ v 90 := u3x0 h.g3.c502 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g3.c488 (neg2 b88) b33
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b100 : ¬ v 100 := u2x0 h.g4.c583 b59
  have b14 : ¬ v 14 := u4x2 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b15)
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b83 : ¬ v 83 := u7x0 (d1386 v h) (neg2 b88) (neg2 b20) (neg2 b93) (neg2 b5) (neg2 b76) (neg2 b86)
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b136 : v 136 := u8x6 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b102
  have b84 : v 84 := u2x1 h.g6.c849 (neg2 b136)
  have b46 : v 46 := u3x2 h.g4.c531 (neg2 b93) (neg2 b84)
  have b44 : ¬ v 44 := u4x2 h.g0.c97 (neg2 b2) (neg2 b7) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g0.c100 (neg2 b5) (neg2 b7) (neg2 b46)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b63 : ¬ v 63 := u3x1 h.g3.c490 (neg2 b88) b45
  exact u2x2 h.g2.c428 b63 b64

theorem d1389 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 2 ∨ ¬ v 50 ∨ ¬ v 32 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b7) (neg2 b32) (neg2 b34)

theorem d1391 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 103 ∨ ¬ v 7 ∨ ¬ v 91 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 138 ∨ v 121 ∨ v 89 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b88 : ¬ v 88 := u3x0 h.g3.c486 (neg2 b55) b21
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  have b104 : v 104 := u8x3 (d1082 v h) (neg2 b79) b121 b138 b120 b103 b15 b137
  have b53 : ¬ v 53 := u3x1 h.g3.c511 (neg2 b91) b16
  have b54 : ¬ v 54 := u3x1 h.g5.c619 (neg2 b104) b15
  exact u2x2 h.g2.c423 b53 b54

theorem d1392 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 88 ∨ ¬ v 90 ∨ ¬ v 7 ∨ ¬ v 91 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b45 : v 45 := u3x2 h.g3.c506 (neg2 b90) (neg2 b84)
  have b64 : ¬ v 64 := u6x0 (d1152 v h) (neg2 b2) (neg2 b5) (neg2 b86) b88 (neg2 b84)
  have b46 : ¬ v 46 := u4x3 h.g0.c100 (neg2 b5) (neg2 b7) (neg2 b45)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  exact u3x3 h.g3.c515 (neg2 b91) (neg2 b63) b46

theorem d1393 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 7 ∨ ¬ v 91 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : ¬ v 38 := u4x2 h.g0.c81 (neg2 b2) (neg2 b5) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g0.c85 (neg2 b5) (neg2 b7) (neg2 b39)
  have b62 : ¬ v 62 := u3x1 h.g3.c472 (neg2 b86) b38
  have b61 : ¬ v 61 := u3x1 h.g3.c514 (neg2 b91) b40
  exact u2x2 h.g2.c427 b61 b62

theorem d1394 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 134 ∨ v 117 ∨ v 100 ∨ ¬ v 7 ∨ ¬ v 91 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 33 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inl z))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : ¬ v 39 := u6x0 (d1393 v h) (neg2 b7) (neg2 b91) (neg2 b2) (neg2 b5) (neg2 b86)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  have b136 : v 136 := u8x6 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b102
  have b53 : ¬ v 53 := u3x1 h.g3.c511 (neg2 b91) b16
  have b84 : v 84 := u2x1 h.g6.c849 (neg2 b136)
  have b88 : ¬ v 88 := u2x0 h.g3.c483 b53
  exact u8x8 (d1392 v h) (neg2 b84) b88 (neg2 b90) (neg2 b7) (neg2 b91) (neg2 b2) (neg2 b5) (neg2 b86)

theorem d1395 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 91 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b34 : ¬ v 34 := u4x3 h.g0.c67 (neg2 b2) (neg2 b7) (neg2 b32)
  have b59 : ¬ v 59 := u3x1 h.g3.c513 (neg2 b91) b34
  have b100 : ¬ v 100 := u2x0 h.g4.c583 b59
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b21 : v 21 := u11x0 (d1391 v h) b103 (neg2 b7) (neg2 b91) b4 (neg2 b2) (neg2 b5) b138 b121 b89 (neg2 b86)
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b117 : ¬ v 117 := u3x0 h.g5.c712 (neg2 b55) b20
  have b134 : ¬ v 134 := u3x0 h.g6.c837 (neg2 b55) b20
  have b39 : ¬ v 39 := u6x0 (d1393 v h) (neg2 b7) (neg2 b91) (neg2 b2) (neg2 b5) (neg2 b86)
  have b90 : ¬ v 90 := u11x0 (d1394 v h) b134 b117 b100 (neg2 b7) (neg2 b91) b4 (neg2 b2) (neg2 b5) b33 (neg2 b86)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b57 : ¬ v 57 := u5x0 (d1363 v h) (neg2 b7) (neg2 b91) (neg2 b88) (neg2 b5)
  have b61 : ¬ v 61 := u3x1 h.g3.c489 (neg2 b88) b39
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b104 : ¬ v 104 := u3x0 h.g5.c622 (neg2 b62) b39
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b81 : ¬ v 81 := u9x0 (d1376 v h) (neg2 b7) b104 (neg2 b91) b27 (neg2 b5) b138 b121 b89
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u5x5 (d1303 v h) (neg2 b62) (neg2 b35) (neg2 b95) (neg2 b32) (neg2 b86)

theorem d1396 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 62 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u5x5 (d1303 v h) (neg2 b62) (neg2 b35) (neg2 b95) (neg2 b32) (neg2 b86)

theorem d1398 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 43 ∨ v 114 ∨ v 97 ∨ ¬ v 50 ∨ ¬ v 77 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b131 : ¬ v 131 := u2x0 h.g6.c808 b63
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b1 : v 1 := u6x0 (d1221 v h) b114 b97 (neg2 b50) b131 (neg2 b77)
  exact u4x4 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d1399 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 57 ∨ ¬ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g2.c370 (neg2 b27) (neg2 b28) (neg2 b45) (neg2 b46)

theorem d1402 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 91 ∨ ¬ v 53 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b41 : v 41 := u3x2 h.g4.c539 (neg2 b94) (neg2 b61)
  exact u4x4 h.g1.c253 (neg2 b16) (neg2 b17) (neg2 b40) (neg2 b41)

theorem d1403 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 94 ∨ ¬ v 82 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b96 : ¬ v 96 := u3x0 h.g4.c554 (neg2 b82) b35
  have b95 : ¬ v 95 := u3x0 h.g4.c546 (neg2 b60) b35
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d1408 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 40 ∨ ¬ v 91 ∨ ¬ v 38 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  exact u4x4 h.g1.c247 (neg2 b14) (neg2 b16) (neg2 b38) (neg2 b40)

theorem d1409 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 58 ∨ ¬ v 81 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b76 : ¬ v 76 := u3x0 h.g3.c453 (neg2 b81) b25
  have b75 : ¬ v 75 := u3x0 h.g2.c445 (neg2 b58) b25
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d1412 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 57 ∨ v 15 ∨ ¬ v 54 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  exact u6x6 (d1250 v h) b27 b122 (neg2 b81) (neg2 b57) b15 (neg2 b54)

theorem d1417 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 99 ∨ v 133 ∨ v 131 ∨ v 116 ∨ ¬ v 50 ∨ v 97 ∨ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inl z))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d1426 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 139 ∨ v 105 ∨ v 122 ∨ v 5 ∨ v 90 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  exact u8x8 (d1277 v h) b15 (neg2 b53) b122 b105 b121 b104 b139 b138

theorem d1427 (v : Nat → Prop) (h : Inputs v) : v 139 ∨ v 105 ∨ v 122 ∨ v 5 ∨ v 103 ∨ v 90 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b139 : ¬ v 139 := fun z => rejected (Or.inl z)
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u7x0 (d1426 v h) b139 b105 b122 b5 b90 b15
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b53 : ¬ v 53 := u8x1 (d1277 v h) b15 b122 b105 b121 b104 b139 b138
  have b88 : ¬ v 88 := u2x0 h.g3.c483 b53
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b50 : ¬ v 50 := u3x1 h.g3.c492 (neg2 b89) b5
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d1429 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 120 ∨ v 137 ∨ v 103 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b82 : v 82 := u2x1 h.g4.c599 (neg2 b102)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b32 : v 32 := u3x2 h.g3.c479 (neg2 b87) (neg2 b82)
  have b4 : v 4 := u3x2 h.g4.c601 (neg2 b102) (neg2 b78)
  have b6 : v 6 := u8x6 (d1086 v h) (neg2 b78) b121 b138 b104 b120 b103 b137
  exact u4x4 h.g1.c156 (neg2 b4) (neg2 b6) (neg2 b32) (neg2 b33)

theorem d1436 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 74 ∨ ¬ v 61 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  exact u5x5 (d1198 v h) (neg2 b74) (neg2 b38) (neg2 b61) (neg2 b44) (neg2 b63)

theorem d1437 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 2 ∨ ¬ v 49 ∨ ¬ v 38 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u4x4 h.g0.c81 (neg2 b2) (neg2 b5) (neg2 b38) (neg2 b39)

theorem d1443 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 37 ∨ ¬ v 74 ∨ ¬ v 39 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u4x4 h.g2.c377 (neg2 b31) (neg2 b33) (neg2 b37) (neg2 b39)

theorem d1444 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 86 ∨ ¬ v 46 ∨ ¬ v 92 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  exact u4x4 h.g2.c397 (neg2 b32) (neg2 b34) (neg2 b44) (neg2 b46)

theorem d1445 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 61 ∨ ¬ v 59 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u5x5 (d1443 v h) (neg2 b59) (neg2 b37) (neg2 b74) (neg2 b39) (neg2 b88)

theorem d1447 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 20 ∨ ¬ v 56 ∨ ¬ v 44 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  exact u4x4 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43) (neg2 b44)

theorem d1448 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 5 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 86 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u6x6 (d1380 v h) (neg2 b39) (neg2 b9) (neg2 b94) (neg2 b2) (neg2 b5) (neg2 b86)

theorem d1449 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 119 ∨ v 136 ∨ ¬ v 96 ∨ ¬ v 9 ∨ v 134 ∨ v 100 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 88 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : ¬ v 32 := u4x2 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b33)
  have b117 : ¬ v 117 := u3x0 h.g5.c714 (neg2 b59) b32
  have b82 : ¬ v 82 := u3x1 h.g4.c554 (neg2 b96) b35
  have b102 : v 102 := u8x7 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136
  exact u2x2 h.g4.c599 (neg2 b102) b82

theorem d1450 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 9 ∨ ¬ v 61 ∨ ¬ v 77 ∨ v 75 ∨ ¬ v 2 ∨ ¬ v 49 ∨ v 4 ∨ ¬ v 88 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b41 : ¬ v 41 := u4x3 h.g0.c86 (neg2 b5) (neg2 b9) (neg2 b39)
  have b38 : ¬ v 38 := u5x3 (d1437 v h) (neg2 b88) (neg2 b2) (neg2 b49) (neg2 b61)
  have b62 : ¬ v 62 := u3x1 h.g3.c472 (neg2 b86) b38
  have b121 : ¬ v 121 := u2x0 h.g5.c741 b62
  have b134 : ¬ v 134 := u3x0 h.g6.c840 (neg2 b61) b38
  have b100 : ¬ v 100 := u3x0 h.g4.c589 (neg2 b61) b38
  have b94 : ¬ v 94 := u6x0 (d1448 v h) (neg2 b5) (neg2 b49) (neg2 b2) (neg2 b86) (neg2 b39)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b45 : ¬ v 45 := u4x3 h.g0.c96 (neg2 b2) (neg2 b5) (neg2 b44)
  have b47 : ¬ v 47 := u4x3 h.g0.c98 (neg2 b2) (neg2 b9) (neg2 b44)
  have b89 : ¬ v 89 := u3x0 h.g3.c498 (neg2 b64) b45
  have b104 : ¬ v 104 := u3x0 h.g5.c623 (neg2 b64) b45
  have b95 : ¬ v 95 := u3x0 h.g4.c548 (neg2 b64) b47
  have b84 : ¬ v 84 := u4x3 (d1129 v h) b47 b94 (neg2 b64)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b83 : ¬ v 83 := u3x1 h.g4.c555 (neg2 b96) b41
  have b80 : ¬ v 80 := u7x1 (d1384 v h) (neg2 b96) (neg2 b2) (neg2 b5) (neg2 b77) b89 (neg2 b86)
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b59 : ¬ v 59 := u12x0 (d1449 v h) b119 b136 (neg2 b96) (neg2 b9) b134 b100 (neg2 b2) (neg2 b5) b4 (neg2 b88) (neg2 b52)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b76 : ¬ v 76 := u7x4 (d1383 v h) b93 b4 (neg2 b49) (neg2 b5) (neg2 b86) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g0.c68 (neg2 b2) (neg2 b9) (neg2 b32)
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b82 : ¬ v 82 := u3x1 h.g4.c554 (neg2 b96) b35
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b15 : ¬ v 15 := u4x1 h.g1.c242 (neg2 b13) (neg2 b37) (neg2 b39)
  exact u8x8 (d1277 v h) b15 (neg2 b53) b122 b105 b121 b104 b139 b138

theorem d1451 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 117 ∨ v 47 ∨ ¬ v 63 ∨ v 41 ∨ ¬ v 9 ∨ v 134 ∨ v 100 ∨ v 94 ∨ ¬ v 2 ∨ v 4 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g0.c68 (neg2 b2) (neg2 b9) (neg2 b32)
  have b95 : ¬ v 95 := u3x0 h.g4.c546 (neg2 b60) b35
  have b82 : ¬ v 82 := u4x2 (d1403 v h) b35 b94 (neg2 b60)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b84 : ¬ v 84 := u4x3 (d1142 v h) b47 b95 (neg2 b63)
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b83 : ¬ v 83 := u3x1 h.g4.c555 (neg2 b96) b41
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b119 : v 119 := u8x5 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b136 b102
  exact u2x2 h.g5.c724 (neg2 b119) b83

theorem d1452 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 61 ∨ ¬ v 77 ∨ v 75 ∨ ¬ v 2 ∨ ¬ v 49 ∨ v 4 ∨ ¬ v 88 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b38 : ¬ v 38 := u5x3 (d1437 v h) (neg2 b88) (neg2 b2) (neg2 b49) (neg2 b61)
  have b62 : ¬ v 62 := u3x1 h.g3.c472 (neg2 b86) b38
  have b115 : ¬ v 115 := u2x0 h.g5.c691 b62
  have b134 : ¬ v 134 := u3x0 h.g6.c840 (neg2 b61) b38
  have b100 : ¬ v 100 := u3x0 h.g4.c589 (neg2 b61) b38
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b94 : ¬ v 94 := u6x0 (d1448 v h) (neg2 b5) (neg2 b49) (neg2 b2) (neg2 b86) (neg2 b39)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b41 : ¬ v 41 := u4x3 h.g0.c86 (neg2 b5) (neg2 b9) (neg2 b39)
  have b64 : ¬ v 64 := u10x0 (d1450 v h) (neg2 b9) (neg2 b61) (neg2 b77) b75 (neg2 b2) (neg2 b49) b4 (neg2 b88) (neg2 b86)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b132 : ¬ v 132 := u2x0 h.g6.c816 b64
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b44 : ¬ v 44 := u4x2 h.g0.c96 (neg2 b2) (neg2 b5) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g0.c101 (neg2 b5) (neg2 b9) (neg2 b45)
  have b117 : ¬ v 117 := u3x0 h.g5.c715 (neg2 b63) b44
  have b60 : ¬ v 60 := u12x0 (d1451 v h) b117 b47 (neg2 b63) b41 (neg2 b9) b134 b100 b94 (neg2 b2) b4 (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b74 : ¬ v 74 := u4x0 (d1445 v h) (neg2 b61) (neg2 b59) (neg2 b88)
  have b1 : v 1 := u6x0 (d1154 v h) (neg2 b49) b98 b115 b132 (neg2 b77)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b31 : ¬ v 31 := u4x2 h.g0.c62 (neg2 b1) (neg2 b5) (neg2 b33)
  have b37 : ¬ v 37 := u4x2 h.g0.c77 (neg2 b1) (neg2 b5) (neg2 b39)
  have b43 : ¬ v 43 := u4x2 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b45)
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d1458 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 17 ∨ ¬ v 95 ∨ ¬ v 14 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b41 : v 41 := u3x2 h.g4.c547 (neg2 b95) (neg2 b62)
  exact u4x4 h.g1.c248 (neg2 b14) (neg2 b17) (neg2 b38) (neg2 b41)

theorem d1459 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 17 ∨ ¬ v 95 ∨ ¬ v 14 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g1.c263 (neg2 b14) (neg2 b17) (neg2 b44) (neg2 b47)

theorem d1465 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 81 ∨ ¬ v 86 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b58 : ¬ v 58 := u3x1 h.g3.c470 (neg2 b86) b26
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  have b57 : ¬ v 57 := u6x3 (d1252 v h) b26 (neg2 b81) b136 b4 (neg2 b52)
  exact u2x2 h.g2.c425 b57 b58

theorem d1469 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ v 90 ∨ ¬ v 58 ∨ ¬ v 26 ∨ ¬ v 81 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b89 : ¬ v 89 := u3x0 h.g3.c495 (neg2 b58) b27
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b139 : ¬ v 139 := u3x0 h.g6.c879 (neg2 b81) b27
  have b105 : ¬ v 105 := u3x0 h.g5.c629 (neg2 b81) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : ¬ v 53 := u8x1 (d1277 v h) b15 b122 b105 b121 b104 b139 b138
  exact u2x2 h.g3.c483 (neg2 b88) b53

theorem d1470 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 5 ∨ ¬ v 2 ∨ ¬ v 77 ∨ ¬ v 58 ∨ ¬ v 26 ∨ ¬ v 81 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b25 : v 25 := u4x0 (d1409 v h) (neg2 b58) (neg2 b81) b74
  have b13 : ¬ v 13 := u4x0 h.g1.c211 (neg2 b14) (neg2 b25) (neg2 b26)
  have b1 : ¬ v 1 := u4x0 h.g0.c46 (neg2 b2) (neg2 b25) (neg2 b26)
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  exact u8x8 (d1136 v h) b1 b131 b114 b97 b98 b115 b132 (neg2 b77)

theorem d1471 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 90 ∨ ¬ v 58 ∨ ¬ v 81 ∨ ¬ v 14 ∨ ¬ v 86 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u4x0 (d1465 v h) (neg2 b81) (neg2 b86) b4
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b5 : ¬ v 5 := u7x0 (d1469 v h) (neg2 b2) b90 (neg2 b58) (neg2 b26) (neg2 b81) (neg2 b14)
  have b88 : ¬ v 88 := u8x0 (d1470 v h) b5 (neg2 b2) (neg2 b77) (neg2 b58) (neg2 b26) (neg2 b81) (neg2 b14)
  have b50 : ¬ v 50 := u4x1 (d1223 v h) b5 (neg2 b77) b88
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b15 : v 15 := u5x1 (d1217 v h) b5 (neg2 b49) (neg2 b77) (neg2 b54)
  exact u4x4 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26) (neg2 b27)

theorem d1473 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 116 ∨ v 99 ∨ v 133 ∨ v 132 ∨ v 115 ∨ ¬ v 49 ∨ v 98 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b114 : ¬ v 114 := u3x0 h.g5.c684 (neg2 b49) b1
  have b131 : ¬ v 131 := u3x0 h.g6.c809 (neg2 b49) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c559 (neg2 b49) b1
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d1474 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 37 ∨ ¬ v 61 ∨ ¬ v 1 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u4x4 h.g0.c78 (neg2 b1) (neg2 b7) (neg2 b37) (neg2 b40)

theorem d1479 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 34 ∨ ¬ v 91 ∨ ¬ v 31 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g2.c393 (neg2 b31) (neg2 b34) (neg2 b43) (neg2 b46)

theorem d1480 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 27 ∨ ¬ v 89 ∨ ¬ v 26 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g2.c366 (neg2 b26) (neg2 b27) (neg2 b44) (neg2 b45)

theorem d1481 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 74 ∨ ¬ v 63 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u5x5 (d1479 v h) (neg2 b63) (neg2 b34) (neg2 b91) (neg2 b31) (neg2 b74)

theorem d1483 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 80 ∨ ¬ v 86 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  have b136 : ¬ v 136 := u3x0 h.g6.c853 (neg2 b80) b20
  have b119 : ¬ v 119 := u3x0 h.g5.c728 (neg2 b80) b20
  have b102 : ¬ v 102 := u3x0 h.g4.c603 (neg2 b80) b20
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b100 : ¬ v 100 := u3x0 h.g4.c587 (neg2 b55) b20
  have b117 : ¬ v 117 := u3x0 h.g5.c712 (neg2 b55) b20
  have b134 : ¬ v 134 := u3x0 h.g6.c837 (neg2 b55) b20
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d1486 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 15 ∨ ¬ v 33 ∨ ¬ v 53 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  exact u4x4 h.g1.c227 (neg2 b13) (neg2 b15) (neg2 b31) (neg2 b33)

theorem d1489 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 80 ∨ v 103 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u4x1 h.g1.c276 (neg2 b20) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c51 (neg2 b2) (neg2 b26) (neg2 b27)
  have b90 : ¬ v 90 := u3x0 h.g3.c502 (neg2 b80) b21
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  exact u7x7 (d1427 v h) b139 b105 b122 b5 b103 b90 b15

theorem d1490 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 88 ∨ v 103 ∨ ¬ v 75 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b27 : ¬ v 27 := u7x0 (d1489 v h) (neg2 b26) (neg2 b2) (neg2 b20) (neg2 b80) b103 b15
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b19 : ¬ v 19 := u4x0 h.g1.c271 (neg2 b20) (neg2 b25) (neg2 b26)
  have b1 : ¬ v 1 := u4x0 h.g0.c46 (neg2 b2) (neg2 b25) (neg2 b26)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b131 : ¬ v 131 := u3x0 h.g6.c812 (neg2 b55) b19
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  exact u8x8 (d1417 v h) b1 b99 b133 b131 b116 (neg2 b50) b97 b114

theorem d1491 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 35 ∨ ¬ v 94 ∨ ¬ v 33 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  exact u4x4 h.g2.c296 (neg2 b21) (neg2 b23) (neg2 b33) (neg2 b35)

theorem d1493 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 75 ∨ ¬ v 20 ∨ ¬ v 86 ∨ v 15 ∨ ¬ v 21 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b5 : v 5 := u7x0 (d985 v h) b75 b120 b103 (neg2 b88) (neg2 b50) b137
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20) (neg2 b21)

theorem d1494 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 35 ∨ ¬ v 94 ∨ ¬ v 33 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b33) (neg2 b35)

theorem d1497 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 135 ∨ v 101 ∨ v 118 ∨ v 4 ∨ v 86 ∨ v 134 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u3x0 h.g3.c462 (neg2 b57) b26
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b70 : ¬ v 70 := u4x0 h.g6.c832 b134 b135 b136
  exact u7x7 (d1187 v h) b26 b70 b101 b118 (neg2 b57) b119 b102

theorem d1498 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 8 ∨ ¬ v 46 ∨ ¬ v 52 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  exact u4x4 h.g1.c183 (neg2 b3) (neg2 b8) (neg2 b43) (neg2 b46)

theorem d1501 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 119 ∨ v 102 ∨ v 136 ∨ v 4 ∨ ¬ v 53 ∨ ¬ v 52 ∨ v 134 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  exact u8x8 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b136 b102

theorem d1502 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 100 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b38 : v 38 := u3x2 h.g4.c589 (neg2 b100) (neg2 b61)
  exact u4x4 h.g1.c246 (neg2 b14) (neg2 b15) (neg2 b38) (neg2 b39)

theorem d1503 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 33 ∨ ¬ v 59 ∨ ¬ v 15 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g1.c236 (neg2 b15) (neg2 b17) (neg2 b33) (neg2 b35)

theorem d1505 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 92 ∨ ¬ v 52 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g1.c193 (neg2 b8) (neg2 b10) (neg2 b46) (neg2 b47)

theorem d1507 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 100 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b2 : v 2 := u3x2 h.g4.c584 (neg2 b100) (neg2 b49)
  exact u4x4 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14) (neg2 b15)

theorem d1508 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 87 ∨ ¬ v 7 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 88 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  have b91 : ¬ v 91 := u3x0 h.g3.c511 (neg2 b53) b16
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  have b28 : ¬ v 28 := u4x3 h.g0.c52 (neg2 b2) (neg2 b7) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b58 : ¬ v 58 := u4x2 (d1284 v h) b28 b91 (neg2 b81)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  exact u2x2 h.g2.c425 b57 b58

theorem d1509 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 100 ∨ ¬ v 15 ∨ ¬ v 88 ∨ ¬ v 2 ∨ ¬ v 50 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u2x1 h.g4.c583 (neg2 b100)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g4.c586 (neg2 b100) (neg2 b53)
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : ¬ v 32 := u4x2 h.g1.c231 (neg2 b14) (neg2 b15) (neg2 b33)
  have b85 : ¬ v 85 := u3x0 h.g3.c463 (neg2 b59) b32
  have b94 : ¬ v 94 := u5x0 (d1503 v h) (neg2 b33) (neg2 b59) (neg2 b15) (neg2 b53)
  have b61 : ¬ v 61 := u5x0 (d1502 v h) (neg2 b100) (neg2 b14) (neg2 b15) (neg2 b88)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b38 : ¬ v 38 := u4x2 h.g0.c82 (neg2 b2) (neg2 b7) (neg2 b40)
  have b86 : ¬ v 86 := u3x0 h.g3.c472 (neg2 b62) b38
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b81 : ¬ v 81 := u7x0 (d1508 v h) (neg2 b87) (neg2 b7) (neg2 b14) (neg2 b15) (neg2 b88) (neg2 b2)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  exact u4x4 h.g0.c13 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d1511 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 33 ∨ ¬ v 59 ∨ ¬ v 15 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  exact u4x4 h.g1.c235 (neg2 b15) (neg2 b16) (neg2 b33) (neg2 b34)

theorem d1512 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 37 ∨ ¬ v 3 ∨ ¬ v 75 ∨ ¬ v 93 ∨ v 32 ∨ v 114 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 88 ∨ ¬ v 2 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b82 : ¬ v 82 := u3x1 h.g3.c479 (neg2 b87) b32
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b8 : v 8 := u3x2 h.g3.c526 (neg2 b93) (neg2 b78)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b40 : ¬ v 40 := u4x3 h.g1.c168 (neg2 b3) (neg2 b8) (neg2 b37)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b83 : ¬ v 83 := u3x1 h.g4.c530 (neg2 b93) b40
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b2) (neg2 b19) (neg2 b20)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b133 : v 133 := u8x2 (d1417 v h) b1 b99 b131 b116 (neg2 b50) b97 b114
  have b84 : v 84 := u2x1 h.g6.c824 (neg2 b133)
  have b44 : v 44 := u3x2 h.g3.c481 (neg2 b87) (neg2 b84)
  have b45 : ¬ v 45 := u4x3 h.g1.c261 (neg2 b14) (neg2 b15) (neg2 b44)
  have b64 : ¬ v 64 := u5x4 (d1447 v h) (neg2 b75) (neg2 b20) (neg2 b56) (neg2 b44)
  have b63 : ¬ v 63 := u3x1 h.g3.c490 (neg2 b88) b45
  exact u2x2 h.g2.c428 b63 b64

theorem d1513 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 100 ∨ ¬ v 15 ∨ ¬ v 88 ∨ ¬ v 2 ∨ ¬ v 50 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u7x0 (d1509 v h) (neg2 b100) (neg2 b15) (neg2 b88) (neg2 b2) (neg2 b50) (neg2 b52)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b59 : v 59 := u2x1 h.g4.c583 (neg2 b100)
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b91 : ¬ v 91 := u5x0 (d1511 v h) (neg2 b33) (neg2 b59) (neg2 b15) (neg2 b53)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b14 : v 14 := u3x2 h.g4.c586 (neg2 b100) (neg2 b53)
  have b32 : ¬ v 32 := u4x2 h.g1.c231 (neg2 b14) (neg2 b15) (neg2 b33)
  have b85 : ¬ v 85 := u3x0 h.g3.c463 (neg2 b59) b32
  have b49 : ¬ v 49 := u5x0 (d1507 v h) (neg2 b100) (neg2 b14) (neg2 b15) (neg2 b88)
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b61 : ¬ v 61 := u5x0 (d1502 v h) (neg2 b100) (neg2 b14) (neg2 b15) (neg2 b88)
  have b114 : ¬ v 114 := u2x0 h.g5.c683 b61
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b87 : ¬ v 87 := u12x0 (d1512 v h) (neg2 b37) (neg2 b3) (neg2 b75) (neg2 b93) b32 b114 (neg2 b14) (neg2 b15) (neg2 b88) (neg2 b2) (neg2 b50)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b13 : ¬ v 13 := u4x0 h.g1.c241 (neg2 b14) (neg2 b37) (neg2 b38)
  have b1 : ¬ v 1 := u4x0 h.g0.c76 (neg2 b2) (neg2 b37) (neg2 b38)
  have b4 : ¬ v 4 := u4x1 h.g1.c166 (neg2 b3) (neg2 b37) (neg2 b38)
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : v 19 := u7x0 (d1318 v h) b97 b131 b114 b1 b74 (neg2 b80)
  exact u4x4 h.g2.c301 (neg2 b19) (neg2 b20) (neg2 b37) (neg2 b38)

theorem d1516 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 20 ∨ ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 50 ∨ ¬ v 14 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b2) (neg2 b19) (neg2 b20)
  have b13 : ¬ v 13 := u4x0 h.g1.c196 (neg2 b14) (neg2 b19) (neg2 b20)
  have b132 : ¬ v 132 := u3x0 h.g6.c817 (neg2 b50) b1
  have b98 : ¬ v 98 := u3x0 h.g4.c567 (neg2 b50) b1
  have b115 : ¬ v 115 := u3x0 h.g5.c692 (neg2 b50) b1
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  exact u8x8 (d1322 v h) b13 b97 (neg2 b77) (neg2 b53) b98 b132 b115 b1

theorem d1523 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 104 ∨ v 138 ∨ v 121 ∨ v 21 ∨ v 15 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u3x0 h.g6.c753 (neg2 b80) b21
  have b105 : ¬ v 105 := u3x0 h.g5.c628 (neg2 b80) b21
  have b139 : ¬ v 139 := u3x0 h.g6.c878 (neg2 b80) b21
  exact u8x8 (d1277 v h) b15 (neg2 b53) b122 b105 b121 b104 b139 b138

theorem d1524 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 62 ∨ ¬ v 92 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  exact u4x4 h.g1.c168 (neg2 b3) (neg2 b8) (neg2 b37) (neg2 b40)

theorem d1525 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 2 ∨ ¬ v 56 ∨ ¬ v 50 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b20) (neg2 b23)

end Cached8101.SixReverse
