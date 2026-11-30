import PEqualNP.Research.L_meta_8101.L_meta_8101_ReverseSixRup01

namespace Cached8101.SixReverse

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d1937 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 86 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : ¬ v 39 := u4x3 h.g0.c77 (neg2 b1) (neg2 b5) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g0.c76 (neg2 b1) (neg2 b2) (neg2 b37)
  have b61 : ¬ v 61 := u3x1 h.g3.c489 (neg2 b88) b39
  have b62 : ¬ v 62 := u3x1 h.g3.c472 (neg2 b86) b38
  exact u2x2 h.g2.c427 b61 b62

theorem d1938 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 114 ∨ v 97 ∨ ¬ v 50 ∨ v 37 ∨ v 31 ∨ ¬ v 86 ∨ ¬ v 88 ∨ v 14 ∨ ¬ v 52 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b136 : v 136 := u8x3 (d1501 v h) b14 b119 b102 b4 (neg2 b53) (neg2 b52) b134
  have b84 : v 84 := u2x1 h.g6.c849 (neg2 b136)
  have b43 : v 43 := u3x2 h.g3.c456 (neg2 b76) (neg2 b84)
  have b45 : ¬ v 45 := u4x3 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43)
  have b63 : v 63 := u7x0 (d1398 v h) (neg2 b43) b114 b97 (neg2 b50) (neg2 b77) (neg2 b86)
  exact u3x3 h.g3.c490 (neg2 b88) (neg2 b63) b45

theorem d1939 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 37 ∨ v 31 ∨ ¬ v 86 ∨ ¬ v 88 ∨ v 14 ∨ ¬ v 52 ∨ v 7 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b49 : ¬ v 49 := u3x1 h.g3.c509 (neg2 b91) b7
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b19 : ¬ v 19 := u4x2 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b21)
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b76 : ¬ v 76 := u13x0 (d1938 v h) b114 b97 (neg2 b50) b37 b31 (neg2 b86) (neg2 b88) b14 (neg2 b52) (neg2 b5) b4 (neg2 b1)
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b60 : ¬ v 60 := u4x0 (d1828 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b62 : ¬ v 62 := u4x0 (d1830 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g2.c385 (neg2 b33) (neg2 b34) (neg2 b39) (neg2 b40)

theorem d1940 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 104 ∨ v 121 ∨ v 89 ∨ v 138 ∨ v 85 ∨ ¬ v 52 ∨ v 7 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b78 : ¬ v 78 := u8x0 (d1805 v h) b135 b101 b118 b4 b134 b117 b100
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b92 : ¬ v 92 := u8x0 (d1935 v h) (neg2 b86) (neg2 b88) b7 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1936 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1937 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b91 : ¬ v 91 := u11x0 (d1939 v h) b37 b31 (neg2 b86) (neg2 b88) b14 (neg2 b52) b7 (neg2 b5) b4 (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b77 : ¬ v 77 := u3x1 h.g3.c525 (neg2 b93) b7
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b15 : v 15 := u10x1 (d1915 v h) (neg2 b80) (neg2 b86) (neg2 b53) b104 b121 b138 (neg2 b5) b4 (neg2 b2)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b13 : ¬ v 13 := u4x2 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b15)
  have b63 : ¬ v 63 := u5x4 (d1868 v h) (neg2 b53) b76 (neg2 b86) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  exact u5x5 (d1808 v h) (neg2 b64) (neg2 b75) (neg2 b56) (neg2 b86) (neg2 b20)

theorem d1941 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 15 ∨ v 104 ∨ v 121 ∨ v 89 ∨ v 138 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b90 : ¬ v 90 := u3x0 h.g3.c501 (neg2 b78) b6
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b139 : ¬ v 139 := u3x0 h.g6.c876 (neg2 b78) b6
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : ¬ v 53 := u8x1 (d1277 v h) b15 b122 b105 b121 b104 b139 b138
  exact u2x2 h.g3.c483 (neg2 b88) b53

theorem d1942 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 117 ∨ v 100 ∨ v 134 ∨ ¬ v 50 ∨ v 97 ∨ v 114 ∨ v 37 ∨ v 31 ∨ ¬ v 88 ∨ ¬ v 86 ∨ ¬ v 52 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b136 : v 136 := u8x6 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b119 b102
  have b84 : v 84 := u2x1 h.g6.c849 (neg2 b136)
  have b43 : v 43 := u3x2 h.g3.c456 (neg2 b76) (neg2 b84)
  have b45 : ¬ v 45 := u4x3 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43)
  have b63 : v 63 := u7x0 (d1398 v h) (neg2 b43) b114 b97 (neg2 b50) (neg2 b77) (neg2 b86)
  exact u3x3 h.g3.c490 (neg2 b88) (neg2 b63) b45

theorem d1943 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 86 ∨ v 15 ∨ v 13 ∨ v 104 ∨ v 121 ∨ v 138 ∨ ¬ v 52 ∨ v 7 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b92 : ¬ v 92 := u8x0 (d1935 v h) (neg2 b86) (neg2 b88) b7 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1936 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1937 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b80 : ¬ v 80 := u10x0 (d1915 v h) b15 (neg2 b86) (neg2 b53) b104 b121 b138 (neg2 b5) b4 (neg2 b2)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b49 : ¬ v 49 := u3x1 h.g3.c509 (neg2 b91) b7
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b134 : ¬ v 134 := u3x0 h.g6.c837 (neg2 b55) b20
  have b100 : ¬ v 100 := u3x0 h.g4.c587 (neg2 b55) b20
  have b117 : ¬ v 117 := u3x0 h.g5.c712 (neg2 b55) b20
  have b76 : ¬ v 76 := u15x0 (d1942 v h) b117 b100 b134 (neg2 b50) b97 b114 b37 b31 (neg2 b88) (neg2 b86) (neg2 b52) (neg2 b5) b4 (neg2 b1)
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b60 : ¬ v 60 := u4x0 (d1828 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b62 : ¬ v 62 := u4x0 (d1830 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g2.c385 (neg2 b33) (neg2 b34) (neg2 b39) (neg2 b40)

theorem d1944 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 6 ∨ ¬ v 1 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : ¬ v 51 := u7x0 (d1934 v h) b7 b6 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b14 : v 14 := u12x0 (d1940 v h) b104 b121 b89 b138 b85 (neg2 b52) b7 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b78 : ¬ v 78 := u7x0 (d1941 v h) b15 b104 b121 b89 b138 b6
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b88 : ¬ v 88 := u13x0 (d1943 v h) (neg2 b86) b15 b13 b104 b121 b138 (neg2 b52) b7 (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b53 : ¬ v 53 := u6x1 (d1260 v h) b15 (neg2 b79) b121 b138 b104
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b75 : ¬ v 75 := u3x0 h.g2.c443 (neg2 b54) b13
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b55 : ¬ v 55 := u9x0 (d1555 v h) (neg2 b74) (neg2 b1) b105 b122 b139 b15 (neg2 b54) (neg2 b5)
  have b91 : ¬ v 91 := u3x0 h.g3.c509 (neg2 b49) b7
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b63 : ¬ v 63 := u4x2 (d1874 v h) b76 (neg2 b86) (neg2 b20)
  have b80 : ¬ v 80 := u3x1 h.g3.c502 (neg2 b90) b21
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u4x4 h.g1.c262 (neg2 b14) (neg2 b16) (neg2 b44) (neg2 b46)

theorem d1945 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b7 : ¬ v 7 := u5x0 (d1923 v h) (neg2 b5) (neg2 b3) (neg2 b2) (neg2 b1)
  exact u6x6 (d1944 v h) b7 b6 (neg2 b1) (neg2 b5) b4 (neg2 b2)

theorem d1946 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 92 ∨ ¬ v 7 ∨ ¬ v 85 ∨ ¬ v 49 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u4x3 h.g0.c63 (neg2 b1) (neg2 b7) (neg2 b31)
  have b59 : ¬ v 59 := u5x3 (d1027 v h) (neg2 b85) (neg2 b1) (neg2 b31) (neg2 b49)
  have b60 : ¬ v 60 := u3x1 h.g3.c521 (neg2 b92) b34
  exact u2x2 h.g2.c426 b59 b60

theorem d1947 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 92 ∨ ¬ v 7 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : ¬ v 38 := u4x3 h.g0.c76 (neg2 b1) (neg2 b2) (neg2 b37)
  have b40 : ¬ v 40 := u4x3 h.g0.c78 (neg2 b1) (neg2 b7) (neg2 b37)
  have b61 : ¬ v 61 := u3x1 h.g3.c464 (neg2 b85) b38
  have b62 : ¬ v 62 := u3x1 h.g3.c522 (neg2 b92) b40
  exact u2x2 h.g2.c427 b61 b62

theorem d1949 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 74 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  exact u4x4 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d1953 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 15 ∨ ¬ v 92 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  exact u4x4 h.g1.c235 (neg2 b15) (neg2 b16) (neg2 b33) (neg2 b34)

theorem d1954 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 15 ∨ ¬ v 92 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b39 : v 39 := u3x2 h.g3.c497 (neg2 b89) (neg2 b62)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  exact u4x4 h.g1.c250 (neg2 b15) (neg2 b16) (neg2 b39) (neg2 b40)

theorem d1955 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 92 ∨ v 120 ∨ v 103 ∨ v 137 ∨ ¬ v 89 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b50 : ¬ v 50 := u3x1 h.g3.c492 (neg2 b89) b5
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b15 : v 15 := u5x1 (d1217 v h) b5 (neg2 b49) (neg2 b77) (neg2 b54)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b60 : ¬ v 60 := u4x0 (d1953 v h) (neg2 b15) (neg2 b92) (neg2 b89)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b71 : ¬ v 71 := u4x0 h.g4.c607 b103 b104 b105
  have b62 : ¬ v 62 := u4x0 (d1954 v h) (neg2 b15) (neg2 b92) (neg2 b89)
  have b121 : ¬ v 121 := u2x0 h.g5.c741 b62
  have b72 : ¬ v 72 := u4x0 h.g5.c732 b120 b121 b122
  have b73 : v 73 := u3x2 h.g2.c431 b71 b72
  have b138 : v 138 := u4x2 h.g6.c857 (neg2 b73) b137 b139
  have b64 : v 64 := u2x1 h.g6.c866 (neg2 b138)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u4x4 h.g1.c265 (neg2 b15) (neg2 b16) (neg2 b45) (neg2 b46)

theorem d1956 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 85 ∨ v 120 ∨ v 103 ∨ v 137 ∨ ¬ v 89 ∨ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : ¬ v 50 := u3x1 h.g3.c492 (neg2 b89) b5
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b77 : ¬ v 77 := u7x0 (d1955 v h) (neg2 b92) b120 b103 b137 (neg2 b89) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b63 : ¬ v 63 := u5x0 (d1949 v h) (neg2 b74) (neg2 b85) (neg2 b2) (neg2 b1)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b60 : ¬ v 60 := u5x0 (d1127 v h) (neg2 b46) (neg2 b92) (neg2 b45) (neg2 b89)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u5x5 (d1027 v h) (neg2 b85) (neg2 b1) (neg2 b31) (neg2 b59) (neg2 b49)

theorem d1958 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 76 ∨ ¬ v 85 ∨ v 100 ∨ v 134 ∨ v 117 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  exact u8x8 (d1774 v h) b20 b100 b134 b117 b118 b101 b135 (neg2 b80)

theorem d1959 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 49 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  exact u4x4 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3) (neg2 b8)

theorem d1960 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 74 ∨ ¬ v 80 ∨ ¬ v 85 ∨ ¬ v 49 ∨ ¬ v 89 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u5x0 (d1949 v h) (neg2 b74) (neg2 b85) (neg2 b2) (neg2 b1)
  have b131 : ¬ v 131 := u2x0 h.g6.c808 b63
  have b114 : ¬ v 114 := u4x0 (d1017 v h) (neg2 b85) (neg2 b74) (neg2 b49)
  have b59 : ¬ v 59 := u5x3 (d1027 v h) (neg2 b85) (neg2 b1) (neg2 b31) (neg2 b49)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b33 : v 33 := u3x2 h.g3.c496 (neg2 b89) (neg2 b60)
  have b19 : v 19 := u6x0 (d1305 v h) b97 (neg2 b80) b131 b114 (neg2 b74)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g1.c287 (neg2 b19) (neg2 b31) (neg2 b33)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d1961 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 91 ∨ v 120 ∨ v 103 ∨ v 137 ∨ v 100 ∨ v 134 ∨ v 117 ∨ ¬ v 89 ∨ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b50 : ¬ v 50 := u3x1 h.g3.c492 (neg2 b89) b5
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b92 : ¬ v 92 := u9x0 (d1956 v h) (neg2 b85) b120 b103 b137 (neg2 b89) b5 (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b76 : ¬ v 76 := u8x1 (d1958 v h) (neg2 b80) (neg2 b85) b100 b134 b117 (neg2 b2) (neg2 b1)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b114 : ¬ v 114 := u4x0 (d1017 v h) (neg2 b85) (neg2 b74) (neg2 b49)
  have b63 : ¬ v 63 := u5x0 (d1949 v h) (neg2 b74) (neg2 b85) (neg2 b2) (neg2 b1)
  have b131 : ¬ v 131 := u2x0 h.g6.c808 b63
  have b31 : ¬ v 31 := u8x0 (d1960 v h) (neg2 b74) (neg2 b80) (neg2 b85) (neg2 b49) (neg2 b89) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b19 : v 19 := u6x0 (d1305 v h) b97 (neg2 b80) b131 b114 (neg2 b74)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  exact u8x8 (d1774 v h) b20 b100 b134 b117 b118 b101 b135 (neg2 b80)

theorem d1962 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 78 ∨ v 100 ∨ v 134 ∨ v 117 ∨ ¬ v 89 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b60 : ¬ v 60 := u4x0 (d1953 v h) (neg2 b15) (neg2 b92) (neg2 b89)
  have b62 : ¬ v 62 := u4x0 (d1954 v h) (neg2 b15) (neg2 b92) (neg2 b89)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b101 : ¬ v 101 := u2x0 h.g4.c591 b60
  have b118 : ¬ v 118 := u2x0 h.g5.c716 b62
  have b20 : ¬ v 20 := u4x2 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b21)
  have b135 : v 135 := u8x1 (d1805 v h) (neg2 b78) b101 b118 b4 b134 b117 b100
  exact u3x3 h.g6.c845 (neg2 b135) (neg2 b56) b20

theorem d1963 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 87 ∨ v 91 ∨ v 100 ∨ v 134 ∨ v 117 ∨ v 75 ∨ ¬ v 89 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b92 : ¬ v 92 := u9x0 (d1962 v h) (neg2 b15) (neg2 b14) (neg2 b78) b100 b134 b117 (neg2 b89) b4
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b55 : v 55 := u2x0 h.g2.c424 b56
  exact u3x3 h.g2.c436 (neg2 b74) (neg2 b55) b19

theorem d1964 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b52 : ¬ v 52 := u3x1 h.g3.c493 (neg2 b89) b6
  have b50 : ¬ v 50 := u3x1 h.g3.c492 (neg2 b89) b5
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b75 : ¬ v 75 := u2x0 h.g2.c441 b50
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b91 : ¬ v 91 := u5x0 (d1959 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b85 : ¬ v 85 := u12x0 (d1961 v h) b91 b120 b103 b137 b100 b134 b117 (neg2 b89) b5 (neg2 b2) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b139 : ¬ v 139 := u3x0 h.g6.c876 (neg2 b78) b6
  have b14 : v 14 := u5x0 (d1790 v h) (neg2 b51) (neg2 b54) (neg2 b78) b4
  have b15 : ¬ v 15 := u12x0 (d1963 v h) (neg2 b14) (neg2 b87) b91 b100 b134 b117 b75 (neg2 b89) b4 (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u3x0 h.g3.c501 (neg2 b78) b6
  exact u7x7 (d1427 v h) b139 b105 b122 b5 b103 b90 b15

theorem d1965 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 7 ∨ ¬ v 92 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u4x3 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b31)
  have b34 : ¬ v 34 := u4x3 h.g0.c63 (neg2 b1) (neg2 b7) (neg2 b31)
  have b59 : ¬ v 59 := u3x1 h.g3.c463 (neg2 b85) b32
  have b60 : ¬ v 60 := u3x1 h.g3.c521 (neg2 b92) b34
  exact u2x2 h.g2.c426 b59 b60

theorem d1966 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 92 ∨ v 116 ∨ v 99 ∨ v 133 ∨ v 76 ∨ ¬ v 14 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b54 : ¬ v 54 := u5x4 (d1150 v h) (neg2 b92) (neg2 b2) (neg2 b50) (neg2 b14)
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b37 : ¬ v 37 := u6x0 (d1947 v h) (neg2 b92) (neg2 b7) (neg2 b85) (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b62 : ¬ v 62 := u3x1 h.g2.c447 (neg2 b75) b37
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b115 : ¬ v 115 := u2x0 h.g5.c691 b62
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b31 : ¬ v 31 := u6x0 (d1965 v h) (neg2 b7) (neg2 b92) (neg2 b85) (neg2 b2) (neg2 b1)
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b67 : v 67 := u3x2 h.g2.c429 b65 b66
  have b132 : v 132 := u4x2 h.g6.c807 (neg2 b67) b131 b133
  have b64 : v 64 := u2x1 h.g6.c816 (neg2 b132)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u4x4 h.g0.c93 (neg2 b1) (neg2 b7) (neg2 b43) (neg2 b46)

theorem d1967 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 49 ∨ v 13 ∨ v 76 ∨ ¬ v 79 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b116 : ¬ v 116 := u3x0 h.g5.c702 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  have b53 : ¬ v 53 := u4x2 (d1697 v h) b13 (neg2 b79) b75
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b114 : ¬ v 114 := u4x0 (d1017 v h) (neg2 b85) (neg2 b74) (neg2 b49)
  have b63 : ¬ v 63 := u5x0 (d1949 v h) (neg2 b74) (neg2 b85) (neg2 b2) (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g5.c694 (neg2 b54) b13
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b98 : ¬ v 98 := u3x0 h.g4.c569 (neg2 b54) b13
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b131 : ¬ v 131 := u2x0 h.g6.c808 b63
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b65 : v 65 := u3x0 h.g2.c429 b66 b67
  have b97 : v 97 := u4x1 h.g4.c557 (neg2 b65) b98 b99
  have b59 : v 59 := u2x1 h.g4.c558 (neg2 b97)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u5x5 (d1027 v h) (neg2 b85) (neg2 b1) (neg2 b31) (neg2 b59) (neg2 b49)

theorem d1968 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 76 ∨ ¬ v 14 ∨ ¬ v 79 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b116 : ¬ v 116 := u3x0 h.g5.c702 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  have b49 : v 49 := u10x0 (d1966 v h) (neg2 b92) b116 b99 b133 b76 (neg2 b14) (neg2 b85) (neg2 b2) (neg2 b1)
  have b75 : v 75 := u8x0 (d1967 v h) (neg2 b49) b13 b76 (neg2 b79) (neg2 b85) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b31 : ¬ v 31 := u6x0 (d1946 v h) (neg2 b92) (neg2 b7) (neg2 b85) (neg2 b49) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1947 v h) (neg2 b92) (neg2 b7) (neg2 b85) (neg2 b2) (neg2 b1)
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b62 : ¬ v 62 := u3x1 h.g2.c447 (neg2 b75) b37
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b115 : ¬ v 115 := u2x0 h.g5.c691 b62
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b67 : v 67 := u3x2 h.g2.c429 b65 b66
  have b132 : v 132 := u4x2 h.g6.c807 (neg2 b67) b131 b133
  have b64 : v 64 := u2x1 h.g6.c816 (neg2 b132)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u4x4 h.g0.c93 (neg2 b1) (neg2 b7) (neg2 b43) (neg2 b46)

theorem d1970 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 32 ∨ ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 90 ∨ v 100 ∨ v 134 ∨ v 117 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : ¬ v 59 := u3x1 h.g3.c463 (neg2 b85) b32
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b118 : ¬ v 118 := u3x0 h.g5.c722 (neg2 b60) b32
  have b135 : ¬ v 135 := u3x0 h.g6.c847 (neg2 b60) b32
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b20 : ¬ v 20 := u4x2 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b21)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b101 : v 101 := u8x5 (d1774 v h) b20 b100 b134 b117 b118 b135 (neg2 b80)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  exact u3x3 h.g4.c595 (neg2 b101) (neg2 b56) b20

theorem d1971 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 91 ∨ ¬ v 53 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u5x5 (d1408 v h) (neg2 b53) (neg2 b40) (neg2 b91) (neg2 b38) (neg2 b85)

theorem d1972 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 16 ∨ ¬ v 91 ∨ ¬ v 14 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g1.c217 (neg2 b14) (neg2 b16) (neg2 b26) (neg2 b28)

theorem d1973 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 43 ∨ ¬ v 64 ∨ ¬ v 50 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g0.c94 (neg2 b1) (neg2 b9) (neg2 b43) (neg2 b47)

theorem d1974 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 15 ∨ ¬ v 75 ∨ ¬ v 50 ∨ v 92 ∨ ¬ v 90 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b59 : ¬ v 59 := u3x1 h.g3.c463 (neg2 b85) b32
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b135 : ¬ v 135 := u3x0 h.g6.c847 (neg2 b60) b32
  have b118 : ¬ v 118 := u3x0 h.g5.c722 (neg2 b60) b32
  have b80 : ¬ v 80 := u9x0 (d1970 v h) b32 (neg2 b15) (neg2 b14) (neg2 b90) b100 b134 b117 (neg2 b85)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b63 : ¬ v 63 := u5x0 (d1931 v h) (neg2 b16) (neg2 b91) (neg2 b85) (neg2 b14)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b44 : ¬ v 44 := u4x3 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43)
  have b101 : ¬ v 101 := u3x0 h.g4.c598 (neg2 b64) b44
  have b57 : ¬ v 57 := u5x0 (d1972 v h) (neg2 b16) (neg2 b91) (neg2 b14) (neg2 b85)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25)
  have b95 : ¬ v 95 := u5x0 (d1973 v h) (neg2 b43) (neg2 b64) (neg2 b50) (neg2 b1)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b119 : ¬ v 119 := u3x0 h.g5.c729 (neg2 b81) b26
  have b102 : ¬ v 102 := u3x0 h.g4.c604 (neg2 b81) b26
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d1975 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 59 ∨ ¬ v 32 ∨ ¬ v 53 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g1.c232 (neg2 b14) (neg2 b16) (neg2 b32) (neg2 b34)

theorem d1976 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 90 ∨ v 120 ∨ v 103 ∨ v 137 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b92 : ¬ v 92 := u7x0 (d1968 v h) b76 (neg2 b14) (neg2 b79) (neg2 b85) (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b75 : v 75 := u3x1 h.g2.c432 b74 b76
  have b15 : v 15 := u8x6 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b137
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b32 : v 32 := u10x0 (d1974 v h) (neg2 b15) (neg2 b75) (neg2 b50) b92 (neg2 b90) (neg2 b85) b4 (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u4x2 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b32)
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b101 : ¬ v 101 := u2x0 h.g4.c591 b60
  have b91 : ¬ v 91 := u5x0 (d1975 v h) (neg2 b59) (neg2 b32) (neg2 b53) (neg2 b14)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b20 : ¬ v 20 := u4x2 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b21)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  exact u8x8 (d1774 v h) b20 b100 b134 b117 b118 b101 b135 (neg2 b80)

theorem d1977 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u5x0 (d1964 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b88 : ¬ v 88 := u3x0 h.g3.c485 (neg2 b51) b6
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b92 : ¬ v 92 := u7x0 (d1968 v h) b76 (neg2 b14) (neg2 b79) (neg2 b85) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u9x0 (d1976 v h) (neg2 b90) b120 b103 b137 (neg2 b85) (neg2 b3) (neg2 b2) (neg2 b1)
  have b91 : ¬ v 91 := u5x0 (d1959 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b75 : v 75 := u8x0 (d1967 v h) (neg2 b49) b13 b76 (neg2 b79) (neg2 b85) (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b15 : v 15 := u8x6 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b137
  have b20 : ¬ v 20 := u4x2 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b21)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  exact u8x8 (d1774 v h) b20 b100 b134 b117 b118 b101 b135 (neg2 b80)

theorem d1978 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 116 ∨ v 99 ∨ v 133 ∨ ¬ v 86 ∨ v 13 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b60 : ¬ v 60 := u4x0 (d1828 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b62 : ¬ v 62 := u4x0 (d1830 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b115 : ¬ v 115 := u2x0 h.g5.c691 b62
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b67 : v 67 := u3x2 h.g2.c429 b65 b66
  have b132 : v 132 := u4x2 h.g6.c807 (neg2 b67) b131 b133
  have b64 : v 64 := u2x1 h.g6.c816 (neg2 b132)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  exact u4x4 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d1979 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 92 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u5x0 (d1977 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b89 : ¬ v 89 := u5x0 (d1964 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b88 : ¬ v 88 := u3x0 h.g3.c485 (neg2 b51) b6
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b78 : ¬ v 78 := u3x1 h.g3.c501 (neg2 b90) b6
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b116 : ¬ v 116 := u3x0 h.g5.c702 (neg2 b79) b13
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b15 : v 15 := u8x6 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b137
  have b75 : ¬ v 75 := u8x0 (d1978 v h) b116 b99 b133 (neg2 b86) b13 (neg2 b2) (neg2 b1)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b91 : ¬ v 91 := u5x0 (d1959 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  exact u4x4 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20) (neg2 b21)

theorem d1980 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 13 ∨ ¬ v 75 ∨ v 85 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b78 : ¬ v 78 := u3x1 h.g3.c501 (neg2 b90) b6
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b116 : ¬ v 116 := u3x0 h.g5.c702 (neg2 b79) b13
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b86 : ¬ v 86 := u8x4 (d1978 v h) (neg2 b75) b116 b99 b133 b13 (neg2 b2) (neg2 b1)
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d1982 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 91 ∨ ¬ v 88 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 52 ∨ v 85 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b63 : ¬ v 63 := u4x0 (d1278 v h) (neg2 b91) (neg2 b15) (neg2 b88)
  have b100 : ¬ v 100 := u7x1 (d1513 v h) (neg2 b75) (neg2 b15) (neg2 b88) (neg2 b2) (neg2 b50) (neg2 b52)
  have b20 : ¬ v 20 := u4x2 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b21)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b134 : ¬ v 134 := u2x0 h.g6.c833 b63
  have b117 : ¬ v 117 := u3x0 h.g5.c712 (neg2 b55) b20
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b78 : ¬ v 78 := u8x0 (d1805 v h) b135 b101 b118 b4 b134 b117 b100
  have b44 : ¬ v 44 := u4x3 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43)
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b86 : ¬ v 86 := u3x0 h.g3.c473 (neg2 b64) b44
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d1983 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 52 ∨ v 85 ∨ v 89 ∨ v 6 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b90 : ¬ v 90 := u7x0 (d1980 v h) b13 (neg2 b75) b85 b6 (neg2 b2) (neg2 b1)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b15 : ¬ v 15 := u10x0 (d1982 v h) (neg2 b91) (neg2 b88) (neg2 b14) (neg2 b75) (neg2 b52) b85 b4 (neg2 b2) (neg2 b1)
  have b78 : ¬ v 78 := u7x0 (d1941 v h) b15 b104 b121 b89 b138 b6
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b60 : ¬ v 60 := u4x0 (d1828 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b62 : ¬ v 62 := u4x0 (d1830 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g2.c385 (neg2 b33) (neg2 b34) (neg2 b39) (neg2 b40)

theorem d1985 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 15 ∨ ¬ v 88 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d1986 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 80 ∨ v 85 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b86 : ¬ v 86 := u4x2 (d1483 v h) b20 (neg2 b80) b4
  have b87 : ¬ v 87 := u3x0 h.g3.c477 (neg2 b80) b20
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d1987 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 52 ∨ v 92 ∨ v 85 ∨ v 89 ∨ v 6 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b90 : ¬ v 90 := u7x0 (d1980 v h) b13 (neg2 b75) b85 b6 (neg2 b2) (neg2 b1)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b91 : ¬ v 91 := u10x0 (d1983 v h) (neg2 b14) (neg2 b75) (neg2 b52) b85 b89 b6 b4 (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b15 : ¬ v 15 := u7x1 (d1985 v h) (neg2 b20) (neg2 b88) (neg2 b14) (neg2 b75) (neg2 b2) (neg2 b1)
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b78 : ¬ v 78 := u7x0 (d1941 v h) b15 b104 b121 b89 b138 b6
  have b86 : ¬ v 86 := u8x4 (d1978 v h) (neg2 b75) b116 b99 b133 b13 (neg2 b2) (neg2 b1)
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d1988 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 39 ∨ ¬ v 33 ∨ ¬ v 61 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g2.c385 (neg2 b33) (neg2 b34) (neg2 b39) (neg2 b40)

theorem d1989 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 52 ∨ v 92 ∨ v 85 ∨ v 89 ∨ v 6 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b14 : ¬ v 14 := u10x0 (d1987 v h) (neg2 b75) (neg2 b52) b92 b85 b89 b6 b4 (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b78 : ¬ v 78 := u8x0 (d1805 v h) b135 b101 b118 b4 b134 b117 b100
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b60 : ¬ v 60 := u4x0 (d1828 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b62 : ¬ v 62 := u4x0 (d1830 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b91 : ¬ v 91 := u5x0 (d1988 v h) (neg2 b39) (neg2 b33) (neg2 b61) (neg2 b59)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b63 : ¬ v 63 := u4x2 (d1874 v h) b76 (neg2 b86) (neg2 b20)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  exact u4x4 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d1990 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 15 ∨ ¬ v 86 ∨ ¬ v 90 ∨ ¬ v 14 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u4x0 (d1465 v h) (neg2 b81) (neg2 b86) b4
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  exact u4x4 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26) (neg2 b27)

theorem d1991 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 96 ∨ ¬ v 86 ∨ ¬ v 54 ∨ ¬ v 74 ∨ ¬ v 14 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b61 : ¬ v 61 := u5x0 (d1566 v h) (neg2 b74) (neg2 b1) (neg2 b91) (neg2 b49)
  have b94 : ¬ v 94 := u5x0 (d1559 v h) (neg2 b55) (neg2 b74) (neg2 b1) (neg2 b49)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  exact u5x5 (d1458 v h) (neg2 b62) (neg2 b17) (neg2 b95) (neg2 b14) (neg2 b86)

theorem d1992 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 13 ∨ ¬ v 14 ∨ v 75 ∨ v 104 ∨ v 121 ∨ v 138 ∨ v 92 ∨ v 85 ∨ v 6 ∨ v 5 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b78 : ¬ v 78 := u3x1 h.g3.c501 (neg2 b90) b6
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b53 : ¬ v 53 := u4x2 (d1697 v h) b13 (neg2 b79) b75
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b15 : v 15 := u8x6 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b137
  have b81 : ¬ v 81 := u6x0 (d1990 v h) (neg2 b15) (neg2 b86) (neg2 b90) (neg2 b14) b4
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b91 : ¬ v 91 := u7x0 (d1991 v h) b96 (neg2 b86) (neg2 b54) (neg2 b74) (neg2 b14) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  exact u4x4 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20) (neg2 b21)

theorem d1993 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 139 ∨ v 105 ∨ v 122 ∨ ¬ v 88 ∨ v 75 ∨ v 104 ∨ v 121 ∨ v 138 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b63 : ¬ v 63 := u4x0 (d1278 v h) (neg2 b91) (neg2 b15) (neg2 b88)
  have b33 : ¬ v 33 := u9x8 (d1279 v h) (neg2 b91) (neg2 b88) b122 b105 b121 b104 b139 b138
  have b137 : ¬ v 137 := u2x0 h.g6.c858 b63
  have b59 : ¬ v 59 := u3x1 h.g3.c488 (neg2 b88) b33
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b120 : v 120 := u6x4 (d1616 v h) b5 b75 b137 b103 (neg2 b88)
  have b61 : v 61 := u2x1 h.g5.c733 (neg2 b120)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u4x4 h.g1.c250 (neg2 b15) (neg2 b16) (neg2 b39) (neg2 b40)

theorem d1994 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 92 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b89 : ¬ v 89 := u5x0 (d1964 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u5x0 (d1977 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u6x0 (d1979 v h) b92 b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b75 : ¬ v 75 := u9x0 (d1989 v h) (neg2 b52) b92 b85 b89 b6 b4 (neg2 b2) (neg2 b1)
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b90 : ¬ v 90 := u13x0 (d1992 v h) b13 (neg2 b14) b75 b104 b121 b138 b92 b85 b6 b5 b4 (neg2 b1)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b91 : ¬ v 91 := u10x0 (d1993 v h) b139 b105 b122 (neg2 b88) b75 b104 b121 b138 b5
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  exact u7x7 (d1516 v h) (neg2 b76) (neg2 b20) (neg2 b2) (neg2 b80) (neg2 b50) (neg2 b14) (neg2 b53)

theorem d1995 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : ¬ v 85 := u5x0 (d1977 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b89 : ¬ v 89 := u5x0 (d1964 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : ¬ v 51 := u6x0 (d1979 v h) b92 b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b75 : ¬ v 75 := u9x0 (d1989 v h) (neg2 b52) b92 b85 b89 b6 b4 (neg2 b2) (neg2 b1)
  have b14 : ¬ v 14 := u6x0 (d1994 v h) b92 b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b91 : ¬ v 91 := u10x0 (d1993 v h) b139 b105 b122 (neg2 b88) b75 b104 b121 b138 b5
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19) (neg2 b20)

theorem d1996 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 13 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : v 92 := u5x0 (d1995 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u5x0 (d1977 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b89 : ¬ v 89 := u5x0 (d1964 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b90 : ¬ v 90 := u7x0 (d1980 v h) b13 (neg2 b75) b85 b6 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b51 : ¬ v 51 := u3x1 h.g3.c485 (neg2 b88) b6
  have b52 : ¬ v 52 := u3x1 h.g3.c518 (neg2 b92) b8
  exact u2x2 h.g2.c422 b51 b52

theorem d1997 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 75 ∨ v 13 ∨ ¬ v 14 ∨ ¬ v 92 ∨ v 85 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b78 : ¬ v 78 := u3x1 h.g3.c501 (neg2 b90) b6
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b53 : ¬ v 53 := u4x2 (d1697 v h) b13 (neg2 b79) b75
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b63 : ¬ v 63 := u4x3 (d1885 v h) (neg2 b74) (neg2 b86) (neg2 b20)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  exact u4x4 h.g1.c262 (neg2 b14) (neg2 b16) (neg2 b44) (neg2 b46)

theorem d1998 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 92 ∨ v 6 ∨ v 5 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b51 : ¬ v 51 := u3x1 h.g3.c485 (neg2 b88) b6
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  exact u4x4 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3) (neg2 b8)

theorem d1999 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b89 : ¬ v 89 := u5x0 (d1964 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u5x0 (d1977 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b92 : v 92 := u5x0 (d1995 v h) b6 (neg2 b3) (neg2 b2) (neg2 b1)
  have b88 : ¬ v 88 := u6x0 (d1998 v h) (neg2 b92) b6 b5 (neg2 b3) (neg2 b1)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x2 (d1889 v h) (neg2 b79) b85 b4
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b75 : ¬ v 75 := u6x0 (d1996 v h) b13 b6 (neg2 b3) (neg2 b2) (neg2 b1)
  exact u7x7 (d1997 v h) (neg2 b90) b75 b13 (neg2 b14) (neg2 b92) b85 b6

theorem d2000 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b92 : ¬ v 92 := u7x0 (d1968 v h) b76 (neg2 b14) (neg2 b79) (neg2 b85) (neg2 b2) (neg2 b1)
  have b32 : v 32 := u10x0 (d1974 v h) (neg2 b15) (neg2 b75) (neg2 b50) b92 (neg2 b90) (neg2 b85) b4 (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u4x2 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b32)
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b91 : ¬ v 91 := u5x0 (d1975 v h) (neg2 b59) (neg2 b32) (neg2 b53) (neg2 b14)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b21)
  have b20 : ¬ v 20 := u4x2 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b21)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  exact u2x2 h.g2.c424 b55 b56

theorem d2001 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b90 : ¬ v 90 := u7x0 (d2000 v h) (neg2 b75) (neg2 b14) (neg2 b85) (neg2 b3) (neg2 b2) (neg2 b1)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b61 : ¬ v 61 := u4x0 (d1971 v h) (neg2 b91) (neg2 b53) (neg2 b85)
  have b57 : ¬ v 57 := u5x0 (d979 v h) (neg2 b6) (neg2 b88) (neg2 b8) (neg2 b91)
  have b63 : ¬ v 63 := u5x0 (d1931 v h) (neg2 b16) (neg2 b91) (neg2 b85) (neg2 b14)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b38 : ¬ v 38 := u4x3 h.g0.c76 (neg2 b1) (neg2 b2) (neg2 b37)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25)
  have b44 : ¬ v 44 := u4x3 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43)
  have b95 : ¬ v 95 := u5x0 (d1973 v h) (neg2 b43) (neg2 b64) (neg2 b50) (neg2 b1)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b119 : ¬ v 119 := u3x0 h.g5.c729 (neg2 b81) b26
  have b102 : ¬ v 102 := u3x0 h.g4.c604 (neg2 b81) b26
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  exact u11x11 (d1796 v h) (neg2 b88) (neg2 b51) b38 (neg2 b37) b44 (neg2 b43) b4 b102 b136 b119 (neg2 b3)

theorem d2002 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 80 ∨ v 100 ∨ v 134 ∨ v 117 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  exact u8x8 (d1774 v h) b20 b100 b134 b117 b118 b101 b135 (neg2 b80)

theorem d2003 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 58 ∨ v 26 ∨ ¬ v 51 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b135 : ¬ v 135 := u3x0 h.g6.c846 (neg2 b58) b26
  have b119 : ¬ v 119 := u3x0 h.g5.c729 (neg2 b81) b26
  have b102 : ¬ v 102 := u3x0 h.g4.c604 (neg2 b81) b26
  have b136 : ¬ v 136 := u3x0 h.g6.c854 (neg2 b81) b26
  exact u8x8 (d1671 v h) b26 b102 b119 b136 (neg2 b58) b4 (neg2 b51) b135

theorem d2004 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 95 ∨ ¬ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  exact u5x5 (d1973 v h) (neg2 b95) (neg2 b43) (neg2 b64) (neg2 b50) (neg2 b1)

theorem d2005 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 88 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b15 : ¬ v 15 := u7x1 (d1985 v h) (neg2 b20) (neg2 b88) (neg2 b14) (neg2 b75) (neg2 b2) (neg2 b1)
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b26 : ¬ v 26 := u8x0 (d1490 v h) (neg2 b2) (neg2 b20) (neg2 b80) (neg2 b88) b103 (neg2 b75) b15
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b81 : ¬ v 81 := u5x0 (d2003 v h) (neg2 b58) b26 (neg2 b51) b4
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b64 : ¬ v 64 := u4x0 (d2004 v h) (neg2 b95) (neg2 b75) (neg2 b1)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  exact u4x4 h.g2.c321 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d2006 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b90 : ¬ v 90 := u7x0 (d2000 v h) (neg2 b75) (neg2 b14) (neg2 b85) (neg2 b3) (neg2 b2) (neg2 b1)
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b91 : ¬ v 91 := u7x0 (d2001 v h) (neg2 b75) (neg2 b14) (neg2 b85) (neg2 b3) (neg2 b2) (neg2 b1)
  have b80 : ¬ v 80 := u11x0 (d2005 v h) (neg2 b88) b138 b104 b121 (neg2 b75) (neg2 b14) (neg2 b85) b4 (neg2 b2) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b37 : ¬ v 37 := u6x0 (d1947 v h) (neg2 b92) (neg2 b7) (neg2 b85) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1965 v h) (neg2 b7) (neg2 b92) (neg2 b85) (neg2 b2) (neg2 b1)
  have b62 : ¬ v 62 := u3x1 h.g2.c447 (neg2 b75) b37
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  exact u4x4 h.g2.c381 (neg2 b32) (neg2 b33) (neg2 b38) (neg2 b39)

theorem d2007 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 79 ∨ v 13 ∨ v 75 ∨ ¬ v 1 ∨ ¬ v 85 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u8x1 (d1967 v h) b75 b13 b76 (neg2 b79) (neg2 b85) (neg2 b2) (neg2 b1)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  exact u2x2 h.g2.c433 (neg2 b74) b49

theorem d2008 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 75 ∨ v 13 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  exact u7x7 (d2007 v h) b76 (neg2 b79) b13 b75 (neg2 b1) (neg2 b85) (neg2 b2)

theorem d2009 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 92 ∨ v 75 ∨ v 13 ∨ v 100 ∨ v 134 ∨ v 117 ∨ ¬ v 85 ∨ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b80 : ¬ v 80 := u8x0 (d1958 v h) (neg2 b76) (neg2 b85) b100 b134 b117 (neg2 b2) (neg2 b1)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : ¬ v 91 := u10x0 (d1993 v h) b139 b105 b122 (neg2 b88) b75 b104 b121 b138 b5
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d2010 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c492 (neg2 b89) b5
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b91 : ¬ v 91 := u5x0 (d1959 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  exact u12x12 (d1961 v h) (neg2 b85) b91 b120 b103 b137 b100 b134 b117 (neg2 b89) b5 (neg2 b2) (neg2 b1)

theorem d2011 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 7 ∨ ¬ v 92 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : ¬ v 44 := u4x3 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g0.c93 (neg2 b1) (neg2 b7) (neg2 b43)
  have b63 : ¬ v 63 := u3x1 h.g3.c465 (neg2 b85) b44
  have b64 : ¬ v 64 := u3x1 h.g3.c523 (neg2 b92) b46
  exact u2x2 h.g2.c428 b63 b64

theorem d2012 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 133 ∨ v 99 ∨ v 116 ∨ ¬ v 56 ∨ v 97 ∨ v 114 ∨ v 131 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b98 : ¬ v 98 := u3x0 h.g4.c570 (neg2 b56) b19
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b115 : ¬ v 115 := u3x0 h.g5.c695 (neg2 b56) b19
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d2013 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u5x0 (d2010 v h) (neg2 b85) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b75 : ¬ v 75 := u6x0 (d2006 v h) (neg2 b14) (neg2 b85) (neg2 b3) (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u6x0 (d2008 v h) b75 b13 (neg2 b85) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b92 : v 92 := u11x1 (d2009 v h) (neg2 b88) b75 b13 b100 b134 b117 (neg2 b85) b5 (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b37 : ¬ v 37 := u6x0 (d1947 v h) (neg2 b92) (neg2 b7) (neg2 b85) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1965 v h) (neg2 b7) (neg2 b92) (neg2 b85) (neg2 b2) (neg2 b1)
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b43 : ¬ v 43 := u6x0 (d2011 v h) (neg2 b7) (neg2 b92) (neg2 b85) (neg2 b2) (neg2 b1)
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b19 : v 19 := u8x0 (d2012 v h) b133 b99 b116 (neg2 b56) b97 b114 b131
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d2014 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b89 : ¬ v 89 := u5x0 (d2010 v h) (neg2 b85) (neg2 b3) (neg2 b2) (neg2 b1)
  have b14 : ¬ v 14 := u5x0 (d2013 v h) (neg2 b85) (neg2 b3) (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u4x1 (d1929 v h) b14 (neg2 b51) b4
  have b53 : ¬ v 53 := u3x1 h.g3.c460 (neg2 b85) b14
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : ¬ v 88 := u2x0 h.g3.c483 b53
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d2015 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 15 ∨ ¬ v 53 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  exact u4x4 h.g0.c115 (neg2 b6) (neg2 b8) (neg2 b15) (neg2 b16)

theorem d2016 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 78 ∨ ¬ v 15 ∨ ¬ v 79 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  have b8 : v 8 := u3x2 h.g3.c526 (neg2 b93) (neg2 b78)
  exact u4x4 h.g0.c115 (neg2 b6) (neg2 b8) (neg2 b15) (neg2 b16)

theorem d2017 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 52 ∨ ¬ v 78 ∨ ¬ v 15 ∨ ¬ v 79 ∨ ¬ v 50 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b17 : ¬ v 17 := u4x3 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b15)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b96 : ¬ v 96 := u3x0 h.g4.c552 (neg2 b79) b17
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2018 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 78 ∨ v 86 ∨ ¬ v 15 ∨ ¬ v 79 ∨ ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 50 ∨ ¬ v 6 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b51 : ¬ v 51 := u5x1 (d2015 v h) (neg2 b91) (neg2 b15) (neg2 b53) (neg2 b6)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b94 : v 94 := u9x0 (d2017 v h) (neg2 b52) (neg2 b78) (neg2 b15) (neg2 b79) (neg2 b50) (neg2 b6) (neg2 b3) (neg2 b1)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g1.c217 (neg2 b14) (neg2 b16) (neg2 b26) (neg2 b28)

theorem d2019 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b133 : ¬ v 133 := u3x0 h.g6.c827 (neg2 b79) b13
  have b99 : ¬ v 99 := u3x0 h.g4.c577 (neg2 b79) b13
  have b116 : ¬ v 116 := u3x0 h.g5.c702 (neg2 b79) b13
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b86 : ¬ v 86 := u8x4 (d1978 v h) (neg2 b75) b116 b99 b133 b13 (neg2 b2) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b93 : ¬ v 93 := u5x0 (d2016 v h) (neg2 b78) (neg2 b15) (neg2 b79) (neg2 b6)
  have b91 : ¬ v 91 := u12x0 (d2018 v h) (neg2 b78) b86 (neg2 b15) (neg2 b79) (neg2 b53) (neg2 b14) (neg2 b50) (neg2 b6) b4 (neg2 b3) (neg2 b1)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b52 : ¬ v 52 := u3x1 h.g3.c518 (neg2 b92) b8
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b51 : v 51 := u2x0 h.g2.c422 b52
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d2020 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25)
  have b86 : ¬ v 86 := u3x0 h.g3.c470 (neg2 b58) b26
  have b135 : ¬ v 135 := u3x0 h.g6.c846 (neg2 b58) b26
  have b118 : ¬ v 118 := u3x0 h.g5.c721 (neg2 b58) b26
  have b101 : ¬ v 101 := u3x0 h.g4.c596 (neg2 b58) b26
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : ¬ v 78 := u8x0 (d1805 v h) b135 b101 b118 b4 b134 b117 b100
  exact u2x2 h.g3.c474 (neg2 b87) b78

theorem d2021 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 57 ∨ ¬ v 51 ∨ ¬ v 88 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  exact u5x5 (d979 v h) (neg2 b57) (neg2 b6) (neg2 b88) (neg2 b8) (neg2 b91)

theorem d2022 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 92 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b79 : ¬ v 79 := u6x0 (d2019 v h) (neg2 b14) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b58 : ¬ v 58 := u6x0 (d2020 v h) (neg2 b51) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b91 : ¬ v 91 := u5x0 (d2021 v h) (neg2 b57) (neg2 b51) (neg2 b88) (neg2 b6)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b15 : ¬ v 15 := u7x1 (d1985 v h) (neg2 b20) (neg2 b88) (neg2 b14) (neg2 b75) (neg2 b2) (neg2 b1)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b26 : ¬ v 26 := u7x1 (d1489 v h) (neg2 b27) (neg2 b2) (neg2 b20) (neg2 b80) b103 b15
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b86 : ¬ v 86 := u8x4 (d1978 v h) (neg2 b75) b116 b99 b133 b13 (neg2 b2) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  exact u4x4 h.g1.c203 (neg2 b14) (neg2 b17) (neg2 b20) (neg2 b23)

theorem d2024 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 87 ∨ ¬ v 52 ∨ ¬ v 75 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2025 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 91 ∨ ¬ v 52 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b57 : v 57 := u7x0 (d2024 v h) (neg2 b87) (neg2 b52) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b26 : v 26 := u7x0 (d1803 v h) (neg2 b57) b135 b118 b4 b101 b86
  exact u4x4 h.g1.c217 (neg2 b14) (neg2 b16) (neg2 b26) (neg2 b28)

theorem d2026 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 52 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b79 : ¬ v 79 := u6x0 (d2019 v h) (neg2 b14) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b86 : v 86 := u8x0 (d2025 v h) (neg2 b91) (neg2 b52) (neg2 b14) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b60 : ¬ v 60 := u4x0 (d1828 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b62 : ¬ v 62 := u4x0 (d1830 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u5x5 (d1988 v h) (neg2 b91) (neg2 b39) (neg2 b33) (neg2 b61) (neg2 b59)

theorem d2027 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b79 : ¬ v 79 := u6x0 (d2019 v h) (neg2 b14) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : ¬ v 51 := u7x0 (d2022 v h) b92 (neg2 b14) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b91 : ¬ v 91 := u7x0 (d2026 v h) (neg2 b52) (neg2 b14) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b15 : ¬ v 15 := u7x1 (d1985 v h) (neg2 b20) (neg2 b88) (neg2 b14) (neg2 b75) (neg2 b2) (neg2 b1)
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b26 : ¬ v 26 := u8x0 (d1490 v h) (neg2 b2) (neg2 b20) (neg2 b80) (neg2 b88) b103 (neg2 b75) b15
  have b86 : ¬ v 86 := u8x4 (d1978 v h) (neg2 b75) b116 b99 b133 b13 (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u7x1 (d1803 v h) b26 b135 b118 b4 b101 b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  exact u7x7 (d2024 v h) b57 (neg2 b87) (neg2 b52) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)

theorem d2028 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 75 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b52 : ¬ v 52 := u3x1 h.g3.c518 (neg2 b92) b8
  have b86 : ¬ v 86 := u3x0 h.g3.c469 (neg2 b56) b20
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  exact u8x8 (d1805 v h) (neg2 b78) b135 b101 b118 b4 b134 b117 b100

theorem d2029 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 21 ∨ ¬ v 55 ∨ ¬ v 51 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  exact u4x4 h.g0.c131 (neg2 b6) (neg2 b10) (neg2 b21) (neg2 b23)

theorem d2030 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b92 : ¬ v 92 := u5x0 (d2028 v h) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b14 : ¬ v 14 := u6x1 (d2027 v h) b92 (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u6x0 (d2020 v h) (neg2 b51) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b91 : ¬ v 91 := u5x0 (d2021 v h) (neg2 b57) (neg2 b51) (neg2 b88) (neg2 b6)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b26 : ¬ v 26 := u4x2 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b27)
  have b94 : ¬ v 94 := u5x0 (d2029 v h) (neg2 b21) (neg2 b55) (neg2 b51) (neg2 b6)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b86 : ¬ v 86 := u4x2 (d1465 v h) b26 (neg2 b81) b4
  have b87 : ¬ v 87 := u3x0 h.g3.c478 (neg2 b81) b26
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d2031 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b92 : ¬ v 92 := u5x0 (d2028 v h) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b14 : ¬ v 14 := u6x1 (d2027 v h) b92 (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b51 : ¬ v 51 := u5x0 (d2030 v h) (neg2 b75) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b78 : ¬ v 78 := u8x0 (d1805 v h) b135 b101 b118 b4 b134 b117 b100
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b60 : ¬ v 60 := u4x0 (d1828 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b62 : ¬ v 62 := u4x0 (d1830 v h) (neg2 b1) (neg2 b75) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b91 : ¬ v 91 := u5x0 (d1988 v h) (neg2 b39) (neg2 b33) (neg2 b61) (neg2 b59)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b63 : ¬ v 63 := u4x2 (d1874 v h) b76 (neg2 b86) (neg2 b20)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  exact u4x4 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d2032 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 88 ∨ v 75 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b77 : ¬ v 77 := u4x2 (d1223 v h) b5 (neg2 b50) b88
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  exact u2x2 h.g3.c449 (neg2 b76) b77

theorem d2033 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 54 ∨ ¬ v 20 ∨ ¬ v 80 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b15 : ¬ v 15 := u4x1 h.g1.c201 (neg2 b14) (neg2 b20) (neg2 b21)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2034 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 49 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  exact u4x4 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3) (neg2 b10)

theorem d2035 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 14 ∨ v 92 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b91 : ¬ v 91 := u5x0 (d1959 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b53 : ¬ v 53 := u3x1 h.g2.c435 (neg2 b74) b13
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b90 : ¬ v 90 := u8x0 (d2033 v h) (neg2 b54) (neg2 b20) (neg2 b80) b103 b120 b137 (neg2 b14)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b15 : ¬ v 15 := u4x1 h.g1.c201 (neg2 b14) (neg2 b20) (neg2 b21)
  have b94 : ¬ v 94 := u5x0 (d2034 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g0.c131 (neg2 b6) (neg2 b21) (neg2 b23)
  have b17 : ¬ v 17 := u4x1 h.g1.c203 (neg2 b14) (neg2 b20) (neg2 b23)
  have b95 : ¬ v 95 := u3x0 h.g4.c544 (neg2 b54) b17
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b78 : ¬ v 78 := u3x1 h.g4.c551 (neg2 b96) b10
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b26 : ¬ v 26 := u4x2 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b27)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  exact u4x4 (d1465 v h) b26 (neg2 b81) (neg2 b86) b4

theorem d2036 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 92 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b88 : v 88 := u7x0 (d2035 v h) (neg2 b14) b92 (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b91 : ¬ v 91 := u10x0 (d1993 v h) b139 b105 b122 (neg2 b88) b75 b104 b121 b138 b5
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  exact u7x7 (d1516 v h) (neg2 b76) (neg2 b20) (neg2 b2) (neg2 b80) (neg2 b50) (neg2 b14) (neg2 b53)

theorem d2037 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 14 ∨ ¬ v 51 ∨ v 85 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b86 : ¬ v 86 := u3x0 h.g3.c468 (neg2 b54) b14
  have b78 : ¬ v 78 := u5x3 (d1790 v h) b14 (neg2 b51) (neg2 b54) b4
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  exact u2x2 h.g3.c474 (neg2 b87) b78

theorem d2038 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b14 : ¬ v 14 := u6x0 (d2036 v h) b92 (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b54 : ¬ v 54 := u5x0 (d2037 v h) b14 (neg2 b51) b85 b4
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b88 : v 88 := u3x0 h.g3.c482 b89 b90
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b91 : ¬ v 91 := u10x0 (d1993 v h) b139 b105 b122 (neg2 b88) b75 b104 b121 b138 b5
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19) (neg2 b20)

theorem d2039 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 16 ∨ ¬ v 74 ∨ ¬ v 14 ∨ ¬ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g1.c217 (neg2 b14) (neg2 b16) (neg2 b26)
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b58 : ¬ v 58 := u3x1 h.g3.c520 (neg2 b92) b28
  exact u2x2 h.g2.c425 b57 b58

theorem d2040 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 102 ∨ v 26 ∨ ¬ v 51 ∨ v 119 ∨ v 4 ∨ v 136 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : v 135 := u8x7 (d1671 v h) b26 b102 b119 b136 (neg2 b58) b4 (neg2 b51)
  exact u3x3 h.g6.c846 (neg2 b135) (neg2 b58) b26

theorem d2041 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 26 ∨ v 94 ∨ ¬ v 51 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  exact u7x7 (d2040 v h) (neg2 b58) b102 b26 (neg2 b51) b119 b4 b136

theorem d2042 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 94 ∨ ¬ v 92 ∨ ¬ v 51 ∨ v 85 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : ¬ v 87 := u5x0 (d2041 v h) b26 b94 (neg2 b51) b4
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b81 : ¬ v 81 := u4x1 (d1465 v h) b26 (neg2 b86) b4
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2043 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 14 ∨ ¬ v 26 ∨ ¬ v 92 ∨ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b53 : ¬ v 53 := u4x2 (d1697 v h) b13 (neg2 b79) b75
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b16 : ¬ v 16 := u7x1 (d2039 v h) (neg2 b26) (neg2 b74) (neg2 b14) (neg2 b92) (neg2 b2) (neg2 b1)
  exact u3x3 h.g3.c519 (neg2 b92) (neg2 b54) b16

theorem d2044 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 26 ∨ v 88 ∨ ¬ v 92 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b79 : ¬ v 79 := u7x0 (d2043 v h) (neg2 b14) (neg2 b26) (neg2 b92) b75 (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b77 : ¬ v 77 := u7x0 (d1955 v h) (neg2 b92) b120 b103 b137 (neg2 b89) b5
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : ¬ v 74 := u7x2 (d2039 v h) (neg2 b26) (neg2 b16) (neg2 b14) (neg2 b92) (neg2 b2) (neg2 b1)
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d2045 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : v 92 := u5x0 (d2038 v h) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b94 : ¬ v 94 := u5x0 (d2034 v h) (neg2 b49) (neg2 b51) (neg2 b3) (neg2 b1)
  have b26 : v 26 := u6x0 (d2042 v h) b94 (neg2 b92) (neg2 b51) b85 b4
  have b14 : ¬ v 14 := u7x0 (d2044 v h) (neg2 b26) b88 (neg2 b92) (neg2 b3) (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b54 : ¬ v 54 := u5x0 (d2037 v h) b14 (neg2 b51) b85 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d2046 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 7 ∨ ¬ v 88 ∨ ¬ v 92 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : ¬ v 28 := u4x3 h.g0.c52 (neg2 b2) (neg2 b7) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b58 : ¬ v 58 := u3x1 h.g3.c520 (neg2 b92) b28
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  exact u2x2 h.g2.c425 b57 b58

theorem d2047 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 15 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  exact u4x4 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b15) (neg2 b17)

theorem d2048 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b92 : v 92 := u5x0 (d2038 v h) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b88 : v 88 := u5x0 (d2045 v h) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b94 : ¬ v 94 := u5x0 (d2047 v h) (neg2 b15) (neg2 b53) (neg2 b51) (neg2 b6)
  have b26 : v 26 := u6x0 (d2042 v h) b94 (neg2 b92) (neg2 b51) b85 b4
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c52 (neg2 b2) (neg2 b7) (neg2 b26)
  have b81 : ¬ v 81 := u3x1 h.g3.c453 (neg2 b76) b25
  have b58 : ¬ v 58 := u3x1 h.g3.c520 (neg2 b92) b28
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2049 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 94 ∨ ¬ v 54 ∨ ¬ v 90 ∨ ¬ v 26 ∨ ¬ v 14 ∨ ¬ v 52 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  exact u4x4 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b15) (neg2 b17)

theorem d2050 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 25 ∨ ¬ v 26 ∨ v 103 ∨ v 120 ∨ v 137 ∨ v 13 ∨ ¬ v 14 ∨ ¬ v 52 ∨ v 75 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b53 : ¬ v 53 := u4x2 (d1697 v h) b13 (neg2 b79) b75
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b15 : ¬ v 15 := u8x0 (d2049 v h) b94 (neg2 b54) (neg2 b90) (neg2 b26) (neg2 b14) (neg2 b52) (neg2 b6)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2052 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 57 ∨ ¬ v 26 ∨ ¬ v 49 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g0.c52 (neg2 b2) (neg2 b7) (neg2 b26) (neg2 b28)

theorem d2053 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 26 ∨ ¬ v 49 ∨ v 92 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b74 : ¬ v 74 := u3x0 h.g2.c437 (neg2 b57) b25
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b91 : ¬ v 91 := u5x0 (d2052 v h) (neg2 b57) (neg2 b26) (neg2 b49) (neg2 b2)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19) (neg2 b20)

theorem d2054 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 89 ∨ ¬ v 26 ∨ ¬ v 49 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : ¬ v 51 := u4x0 (d2048 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b61 : ¬ v 61 := u5x0 (d1566 v h) (neg2 b74) (neg2 b1) (neg2 b91) (neg2 b49)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b117 : ¬ v 117 := u2x0 h.g5.c708 b61
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b39 : v 39 := u3x2 h.g3.c497 (neg2 b89) (neg2 b62)
  have b100 : ¬ v 100 := u3x0 h.g4.c587 (neg2 b55) b20
  have b134 : ¬ v 134 := u3x0 h.g6.c837 (neg2 b55) b20
  have b38 : ¬ v 38 := u4x2 h.g2.c351 (neg2 b26) (neg2 b27) (neg2 b39)
  have b78 : ¬ v 78 := u8x0 (d1805 v h) b135 b101 b118 b4 b134 b117 b100
  have b86 : ¬ v 86 := u3x0 h.g3.c472 (neg2 b62) b38
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  exact u3x3 h.g3.c457 b85 b86 b87

theorem d2055 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 88 ∨ ¬ v 14 ∨ v 92 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b51 : ¬ v 51 := u4x0 (d2048 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b90 : ¬ v 90 := u11x0 (d2050 v h) b25 (neg2 b26) b103 b120 b137 b13 (neg2 b14) (neg2 b52) b75 (neg2 b6)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b57 : ¬ v 57 := u7x0 (d2053 v h) (neg2 b26) (neg2 b49) b92 (neg2 b3) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b15 : ¬ v 15 := u4x1 h.g1.c216 (neg2 b14) (neg2 b26) (neg2 b27)
  have b77 : ¬ v 77 := u5x3 (d1217 v h) b5 b15 (neg2 b49) (neg2 b54)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b91 : ¬ v 91 := u9x0 (d2054 v h) (neg2 b74) (neg2 b27) (neg2 b89) (neg2 b26) (neg2 b49) (neg2 b3) (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : ¬ v 20 := u4x0 h.g1.c276 (neg2 b21) (neg2 b26) (neg2 b27)
  exact u4x4 (d1986 v h) b20 (neg2 b80) b85 b4

theorem d2056 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 35 ∨ ¬ v 59 ∨ ¬ v 9 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g0.c73 (neg2 b7) (neg2 b9) (neg2 b34) (neg2 b35)

theorem d2057 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 76 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19) (neg2 b20)

theorem d2058 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 26 ∨ ¬ v 49 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b86 : v 86 := u7x6 (d1803 v h) b26 (neg2 b57) b135 b118 b4 b101
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u5x5 (d2056 v h) (neg2 b91) (neg2 b35) (neg2 b59) (neg2 b9) (neg2 b49)

theorem d2059 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 94 ∨ v 26 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b81 : ¬ v 81 := u4x1 (d1465 v h) b26 (neg2 b86) b4
  have b58 : ¬ v 58 := u3x1 h.g3.c470 (neg2 b86) b26
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2060 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 26 ∨ v 88 ∨ v 92 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : ¬ v 51 := u4x0 (d2048 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b15 : v 15 := u7x6 (d1427 v h) b139 b105 b122 b5 b103 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b80 : ¬ v 80 := u5x0 (d2057 v h) (neg2 b76) (neg2 b3) (neg2 b2) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b94 : ¬ v 94 := u9x0 (d2058 v h) (neg2 b91) (neg2 b89) b26 (neg2 b49) b101 b135 b118 b4
  have b86 : ¬ v 86 := u4x0 (d2059 v h) b94 b26 b4
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b17 : ¬ v 17 := u4x3 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b15)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  exact u3x3 h.g4.c544 (neg2 b95) (neg2 b54) b17

theorem d2061 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 74 ∨ v 26 ∨ ¬ v 49 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : ¬ v 51 := u4x0 (d2048 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b61 : ¬ v 61 := u5x0 (d1566 v h) (neg2 b74) (neg2 b1) (neg2 b91) (neg2 b49)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b94 : ¬ v 94 := u5x0 (d1559 v h) (neg2 b55) (neg2 b74) (neg2 b1) (neg2 b49)
  have b117 : ¬ v 117 := u2x0 h.g5.c708 b61
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b86 : ¬ v 86 := u4x0 (d2059 v h) b94 b26 b4
  have b100 : ¬ v 100 := u3x0 h.g4.c587 (neg2 b55) b20
  have b134 : ¬ v 134 := u3x0 h.g6.c837 (neg2 b55) b20
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : ¬ v 78 := u8x0 (d1805 v h) b135 b101 b118 b4 b134 b117 b100
  exact u2x2 h.g3.c474 (neg2 b87) b78

theorem d2062 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 89 ∨ ¬ v 74 ∨ v 26 ∨ ¬ v 49 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b86 : v 86 := u7x6 (d1803 v h) b26 (neg2 b57) b135 b118 b4 b101
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g0.c64 (neg2 b1) (neg2 b9) (neg2 b31) (neg2 b35)

theorem d2063 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 14 ∨ v 92 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : ¬ v 51 := u4x0 (d2048 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b26 : ¬ v 26 := u7x0 (d2055 v h) b88 (neg2 b14) b92 (neg2 b3) (neg2 b2) (neg2 b1)
  have b76 : ¬ v 76 := u7x0 (d2060 v h) b26 b88 b92 (neg2 b3) (neg2 b2) (neg2 b1)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b53 : ¬ v 53 := u3x1 h.g2.c435 (neg2 b74) b13
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b91 : ¬ v 91 := u7x0 (d2061 v h) (neg2 b74) b26 (neg2 b49) (neg2 b3) (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b90 : ¬ v 90 := u8x0 (d2033 v h) (neg2 b54) (neg2 b20) (neg2 b80) b103 b120 b137 (neg2 b14)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b94 : ¬ v 94 := u10x0 (d2062 v h) (neg2 b89) (neg2 b74) b26 (neg2 b49) b101 b135 b118 b4 (neg2 b1)
  have b86 : ¬ v 86 := u4x0 (d2059 v h) b94 b26 b4
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b10 : ¬ v 10 := u4x1 h.g0.c131 (neg2 b6) (neg2 b21) (neg2 b23)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  exact u4x4 (d1743 v h) b10 b94 (neg2 b78) (neg2 b52)

theorem d2064 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 92 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b88 : v 88 := u6x0 (d2063 v h) (neg2 b14) b92 (neg2 b3) (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b80 : ¬ v 80 := u5x0 (d2057 v h) (neg2 b76) (neg2 b3) (neg2 b2) (neg2 b1)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : ¬ v 91 := u10x0 (d1993 v h) b139 b105 b122 (neg2 b88) b75 b104 b121 b138 b5
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d2065 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 10 ∨ v 94 ∨ ¬ v 58 ∨ v 25 ∨ ¬ v 54 ∨ ¬ v 49 ∨ v 75 ∨ ¬ v 6 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b81 : ¬ v 81 := u4x2 (d1409 v h) b25 (neg2 b58) b74
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b15 : v 15 := u5x1 (d1217 v h) b5 (neg2 b49) (neg2 b77) (neg2 b54)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b17 : ¬ v 17 := u4x3 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b15)
  exact u3x3 h.g4.c544 (neg2 b95) (neg2 b54) b17

theorem d2066 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 88 ∨ v 92 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b14 : ¬ v 14 := u5x0 (d2064 v h) b92 (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b86 : ¬ v 86 := u3x0 h.g3.c468 (neg2 b54) b14
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b51 : ¬ v 51 := u4x0 (d2048 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b57 : ¬ v 57 := u7x0 (d2053 v h) (neg2 b26) (neg2 b49) b92 (neg2 b3) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b74 : v 74 := u10x0 (d2065 v h) (neg2 b10) b94 (neg2 b58) b25 (neg2 b54) (neg2 b49) b75 (neg2 b6) b5
  have b91 : ¬ v 91 := u9x0 (d2054 v h) (neg2 b74) (neg2 b27) (neg2 b89) (neg2 b26) (neg2 b49) (neg2 b3) (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b56 : ¬ v 56 := u5x4 (d1597 v h) (neg2 b89) (neg2 b26) (neg2 b58) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  exact u2x2 h.g2.c424 b55 b56

theorem d2067 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 92 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b14 : ¬ v 14 := u5x0 (d2064 v h) b92 (neg2 b3) (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b51 : ¬ v 51 := u4x0 (d2048 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b86 : ¬ v 86 := u3x0 h.g3.c468 (neg2 b54) b14
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b26 : ¬ v 26 := u6x0 (d2066 v h) b88 b92 (neg2 b3) (neg2 b2) (neg2 b1)
  have b76 : ¬ v 76 := u7x0 (d2060 v h) b26 b88 b92 (neg2 b3) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u7x1 (d1803 v h) b26 b135 b118 b4 b101 b86
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b91 : ¬ v 91 := u7x0 (d2061 v h) (neg2 b74) b26 (neg2 b49) (neg2 b3) (neg2 b2) (neg2 b1)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b15 : ¬ v 15 := u4x2 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b17)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b23 : ¬ v 23 := u4x3 h.g0.c131 (neg2 b6) (neg2 b10) (neg2 b21)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  exact u4x4 (d1780 v h) b23 b94 (neg2 b56) (neg2 b80)

theorem d2068 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b88 : v 88 := u5x0 (d2067 v h) b92 (neg2 b3) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b80 : ¬ v 80 := u5x0 (d2057 v h) (neg2 b76) (neg2 b3) (neg2 b2) (neg2 b1)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : ¬ v 91 := u10x0 (d1993 v h) b139 b105 b122 (neg2 b88) b75 b104 b121 b138 b5
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d2069 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b92 : v 92 := u4x0 (d2068 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x0 (d2048 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b14 : ¬ v 14 := u7x0 (d2044 v h) (neg2 b26) b88 (neg2 b92) (neg2 b3) (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b77 : ¬ v 77 := u7x0 (d1955 v h) (neg2 b92) b120 b103 b137 (neg2 b89) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  exact u4x4 h.g1.c145 (neg2 b6) (neg2 b8) (neg2 b27) (neg2 b28)

theorem d2070 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 103 ∨ v 120 ∨ v 137 ∨ v 88 ∨ ¬ v 92 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b89 : ¬ v 89 := u7x5 (d1955 v h) (neg2 b77) (neg2 b92) b120 b103 b137 b5
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d2071 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 74 ∨ v 26 ∨ ¬ v 49 ∨ ¬ v 8 ∨ ¬ v 92 ∨ v 101 ∨ v 135 ∨ v 118 ∨ ¬ v 6 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b94 : ¬ v 94 := u10x0 (d2062 v h) (neg2 b89) (neg2 b74) b26 (neg2 b49) b101 b135 b118 b4 (neg2 b1)
  have b86 : ¬ v 86 := u4x0 (d2059 v h) b94 b26 b4
  have b57 : ¬ v 57 := u7x1 (d1803 v h) b26 b135 b118 b4 b101 b86
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  exact u4x4 h.g1.c145 (neg2 b6) (neg2 b8) (neg2 b27) (neg2 b28)

theorem d2072 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b5 : ¬ v 5 := u4x0 (d1945 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u4x0 (d1999 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u4x0 (d2014 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u4x0 (d2031 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x0 (d2048 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b92 : v 92 := u4x0 (d2068 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b88 : ¬ v 88 := u3x0 h.g3.c484 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b26 : ¬ v 26 := u4x0 (d2069 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b77 : ¬ v 77 := u7x0 (d2070 v h) b103 b120 b137 b88 (neg2 b92) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b89 : ¬ v 89 := u12x0 (d2071 v h) (neg2 b74) b26 (neg2 b49) (neg2 b8) (neg2 b92) b101 b135 b118 (neg2 b6) b4 (neg2 b1)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x2 (d1889 v h) (neg2 b79) b85 b4
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b53 : ¬ v 53 := u3x1 h.g2.c435 (neg2 b74) b13
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b15 : ¬ v 15 := u4x2 h.g0.c115 (neg2 b6) (neg2 b8) (neg2 b16)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2073 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 26 ∨ v 92 ∨ ¬ v 90 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b6 : ¬ v 6 := u5x4 (d2047 v h) (neg2 b94) (neg2 b15) (neg2 b53) (neg2 b51)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b85 : v 85 := u7x3 (d1980 v h) (neg2 b90) b13 (neg2 b75) b6 (neg2 b2) (neg2 b1)
  have b32 : v 32 := u10x0 (d1974 v h) (neg2 b15) (neg2 b75) (neg2 b50) b92 (neg2 b90) (neg2 b85) b4 (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u4x2 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b32)
  have b35 : ¬ v 35 := u4x3 h.g1.c233 (neg2 b14) (neg2 b17) (neg2 b32)
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b59 : ¬ v 59 := u3x1 h.g4.c538 (neg2 b94) b35
  exact u2x2 h.g2.c426 b59 b60

theorem d2074 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 26 ∨ ¬ v 90 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  exact u4x4 h.g0.c113 (neg2 b4) (neg2 b10) (neg2 b14) (neg2 b17)

theorem d2075 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 26 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g1.c142 (neg2 b4) (neg2 b8) (neg2 b26) (neg2 b28)

theorem d2076 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 10 ∨ ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  exact u4x4 h.g0.c128 (neg2 b4) (neg2 b10) (neg2 b20) (neg2 b23)

theorem d2077 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 15 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2078 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 14 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 26 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  have b27 : ¬ v 27 := u4x3 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26)
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  exact u7x7 (d1887 v h) (neg2 b79) b86 b120 b103 b137 b15 b14

theorem d2079 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 92 ∨ ¬ v 90 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b4 : v 4 := u10x0 (d2073 v h) (neg2 b26) b92 (neg2 b90) b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b14 : ¬ v 14 := u10x0 (d2074 v h) (neg2 b4) (neg2 b26) (neg2 b90) b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b87 : ¬ v 87 := u3x0 h.g3.c476 (neg2 b79) b14
  have b53 : ¬ v 53 := u4x2 (d1691 v h) b14 (neg2 b79) b86
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b91 : ¬ v 91 := u5x0 (d2075 v h) (neg2 b4) (neg2 b57) (neg2 b26) (neg2 b51)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b15 : v 15 := u10x0 (d2078 v h) b14 (neg2 b4) (neg2 b57) (neg2 b26) (neg2 b79) b138 b104 b121 b52
  have b19 : ¬ v 19 := u4x2 h.g1.c197 (neg2 b13) (neg2 b15) (neg2 b21)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b81 : ¬ v 81 := u5x2 (d1843 v h) (neg2 b90) (neg2 b80) (neg2 b26) (neg2 b20)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  exact u5x5 (d2076 v h) (neg2 b55) (neg2 b10) (neg2 b94) (neg2 b85) (neg2 b4)

theorem d2080 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 15 ∨ v 13 ∨ v 26 ∨ ¬ v 90 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b6 : ¬ v 6 := u5x4 (d2047 v h) (neg2 b94) (neg2 b15) (neg2 b53) (neg2 b51)
  have b85 : ¬ v 85 := u3x0 h.g3.c462 (neg2 b57) b26
  exact u7x7 (d1980 v h) (neg2 b90) b13 (neg2 b75) b85 b6 (neg2 b2) (neg2 b1)

theorem d2081 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 92 ∨ ¬ v 90 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : ¬ v 26 := u9x0 (d2079 v h) b92 (neg2 b90) b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b94 : ¬ v 94 := u8x0 (d2080 v h) (neg2 b15) b13 b26 (neg2 b90) (neg2 b75) (neg2 b2) (neg2 b1)
  have b87 : ¬ v 87 := u5x0 (d2041 v h) b26 b94 (neg2 b51) b4
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b32 : v 32 := u10x0 (d1974 v h) (neg2 b15) (neg2 b75) (neg2 b50) b92 (neg2 b90) (neg2 b85) b4 (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u4x2 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b32)
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b91 : ¬ v 91 := u5x0 (d1975 v h) (neg2 b59) (neg2 b32) (neg2 b53) (neg2 b14)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  exact u4x4 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20) (neg2 b21)

theorem d2082 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  exact u4x4 h.g0.c112 (neg2 b4) (neg2 b8) (neg2 b14) (neg2 b16)

theorem d2083 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 92 ∨ ¬ v 90 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : v 4 := u9x0 (d2081 v h) b92 (neg2 b90) b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u9x0 (d2079 v h) b92 (neg2 b90) b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b6 : ¬ v 6 := u4x1 h.g0.c111 (neg2 b4) (neg2 b14) (neg2 b15)
  have b94 : ¬ v 94 := u8x0 (d2080 v h) (neg2 b15) b13 b26 (neg2 b90) (neg2 b75) (neg2 b2) (neg2 b1)
  have b85 : v 85 := u7x3 (d1980 v h) (neg2 b90) b13 (neg2 b75) b6 (neg2 b2) (neg2 b1)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b20 : ¬ v 20 := u4x2 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b21)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b9 : ¬ v 9 := u4x1 h.g0.c34 (neg2 b1) (neg2 b19) (neg2 b23)
  have b17 : ¬ v 17 := u4x1 h.g1.c206 (neg2 b15) (neg2 b21) (neg2 b23)
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  have b96 : ¬ v 96 := u3x0 h.g4.c552 (neg2 b79) b17
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2084 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 13 ∨ ¬ v 54 ∨ ¬ v 50 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  exact u4x4 h.g0.c19 (neg2 b1) (neg2 b9) (neg2 b13) (neg2 b17)

theorem d2085 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 15 ∨ v 14 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : ¬ v 53 := u4x2 (d1691 v h) b14 (neg2 b79) b86
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b101 : ¬ v 101 := u3x0 h.g4.c594 (neg2 b54) b14
  have b135 : ¬ v 135 := u3x0 h.g6.c844 (neg2 b54) b14
  have b118 : ¬ v 118 := u3x0 h.g5.c719 (neg2 b54) b14
  have b87 : ¬ v 87 := u3x0 h.g3.c476 (neg2 b79) b14
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b119 : ¬ v 119 := u3x0 h.g5.c727 (neg2 b79) b14
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b21 : ¬ v 21 := u13x12 (d1537 v h) b14 b138 b104 b121 b15 b119 b101 b135 b86 b118 (neg2 b20) (neg2 b79)
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  exact u7x7 (d1887 v h) (neg2 b79) b86 b120 b103 b137 b15 b14

theorem d2086 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 90 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b26 : ¬ v 26 := u9x0 (d2079 v h) b92 (neg2 b90) b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b14 : ¬ v 14 := u9x0 (d2083 v h) b92 (neg2 b90) b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b87 : ¬ v 87 := u3x0 h.g3.c476 (neg2 b79) b14
  have b53 : ¬ v 53 := u4x2 (d1691 v h) b14 (neg2 b79) b86
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b95 : ¬ v 95 := u5x0 (d2084 v h) (neg2 b13) (neg2 b54) (neg2 b50) (neg2 b1)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b15 : ¬ v 15 := u4x1 h.g1.c212 (neg2 b13) (neg2 b25) (neg2 b27)
  have b55 : ¬ v 55 := u8x0 (d2085 v h) b15 b14 (neg2 b79) b138 b104 b121 b86
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b28 : v 28 := u4x0 (d1284 v h) b91 (neg2 b58) (neg2 b81)
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  exact u4x4 h.g1.c213 (neg2 b13) (neg2 b16) (neg2 b25) (neg2 b28)

theorem d2087 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 76 ∨ ¬ v 90 ∨ v 138 ∨ v 104 ∨ v 121 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : v 92 := u8x0 (d2086 v h) (neg2 b90) b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b85 : ¬ v 85 := u7x4 (d1968 v h) (neg2 b92) b76 (neg2 b14) (neg2 b79) (neg2 b2) (neg2 b1)
  have b54 : ¬ v 54 := u5x4 (d1150 v h) (neg2 b92) (neg2 b2) (neg2 b50) (neg2 b14)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b6 : v 6 := u7x4 (d1980 v h) (neg2 b90) b13 (neg2 b75) b85 (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  have b4 : ¬ v 4 := u4x0 h.g0.c111 (neg2 b6) (neg2 b14) (neg2 b15)
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  exact u8x8 (d1805 v h) (neg2 b78) b135 b101 b118 b4 b134 b117 b100

theorem d2088 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 88 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b89 : ¬ v 89 := u3x0 h.g3.c492 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b77 : ¬ v 77 := u4x2 (d1223 v h) b5 (neg2 b50) b88
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b92 : v 92 := u8x0 (d2086 v h) (neg2 b90) b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b14 : ¬ v 14 := u9x0 (d2087 v h) b76 (neg2 b90) b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u4x2 (d1691 v h) b14 (neg2 b79) b86
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  exact u4x4 h.g0.c18 (neg2 b1) (neg2 b7) (neg2 b13) (neg2 b16)

theorem d2089 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 94 ∨ ¬ v 53 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  exact u4x4 h.g0.c118 (neg2 b8) (neg2 b10) (neg2 b16) (neg2 b17)

theorem d2090 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 78 ∨ ¬ v 53 ∨ ¬ v 79 ∨ v 92 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b91 : ¬ v 91 := u4x0 (d2089 v h) (neg2 b94) (neg2 b53) (neg2 b51)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  have b8 : v 8 := u3x2 h.g3.c526 (neg2 b93) (neg2 b78)
  exact u4x4 h.g0.c118 (neg2 b8) (neg2 b10) (neg2 b16) (neg2 b17)

theorem d2091 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 90 ∨ v 92 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : ¬ v 54 := u3x1 h.g2.c443 (neg2 b75) b13
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b85 : ¬ v 85 := u8x0 (d1933 v h) b92 (neg2 b53) (neg2 b14) (neg2 b90) (neg2 b5) (neg2 b2) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b6 : v 6 := u7x4 (d1980 v h) (neg2 b90) b13 (neg2 b75) b85 (neg2 b2) (neg2 b1)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b4 : ¬ v 4 := u4x2 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b6)
  have b94 : ¬ v 94 := u6x0 (d2090 v h) (neg2 b78) (neg2 b53) (neg2 b79) b92 (neg2 b51)
  have b26 : v 26 := u5x1 (d2041 v h) (neg2 b87) b94 (neg2 b51) b4
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b81 : ¬ v 81 := u3x1 h.g3.c503 (neg2 b90) b27
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2092 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 92 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : ¬ v 14 := u7x0 (d2091 v h) (neg2 b90) b92 (neg2 b5) (neg2 b75) (neg2 b2) (neg2 b1)
  have b4 : v 4 := u4x3 (d1929 v h) b14 (neg2 b79) (neg2 b51)
  have b53 : ¬ v 53 := u4x2 (d1691 v h) b14 (neg2 b79) b86
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b15 : v 15 := u7x5 (d1887 v h) (neg2 b79) b86 b120 b103 b137 b14
  exact u4x4 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13) (neg2 b15)

theorem d2094 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b14 : ¬ v 14 := u4x3 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b13)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b91 : ¬ v 91 := u10x2 (d1927 v h) b14 b74 b86 (neg2 b89) (neg2 b51) (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b85 : v 85 := u5x3 (d2037 v h) (neg2 b54) b14 (neg2 b51) b4
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  exact u6x6 (d1930 v h) (neg2 b21) (neg2 b85) (neg2 b75) (neg2 b5) (neg2 b2) (neg2 b1)

theorem d2095 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b4 : v 4 := u6x0 (d2094 v h) (neg2 b89) (neg2 b5) (neg2 b75) (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b78 : ¬ v 78 := u8x0 (d1086 v h) b121 b138 b104 b120 b103 b6 b137
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b21 : ¬ v 21 := u6x0 (d1930 v h) (neg2 b85) (neg2 b75) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u6x0 (d1910 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b91 : v 91 := u6x2 (d1869 v h) b21 b121 b104 (neg2 b89) b138
  have b64 : ¬ v 64 := u3x1 h.g3.c448 (neg2 b75) b43
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b44 : v 44 := u3x2 h.g3.c465 (neg2 b85) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g1.c187 (neg2 b4) (neg2 b8) (neg2 b44) (neg2 b46)

theorem d2096 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 104 ∨ v 121 ∨ v 138 ∨ ¬ v 79 ∨ ¬ v 5 ∨ v 86 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  have b15 : v 15 := u6x0 (d1260 v h) (neg2 b53) (neg2 b79) b121 b138 b104
  exact u4x4 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14) (neg2 b15)

theorem d2097 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b5 : v 5 := u5x0 (d2088 v h) b88 (neg2 b75) (neg2 b2) (neg2 b1)
  have b89 : ¬ v 89 := u5x0 (d2095 v h) (neg2 b5) (neg2 b75) (neg2 b2) (neg2 b1)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b92 : v 92 := u6x1 (d2092 v h) (neg2 b90) (neg2 b5) (neg2 b75) (neg2 b2) (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b53 : ¬ v 53 := u8x0 (d2096 v h) b104 b121 b138 (neg2 b79) (neg2 b5) b86 (neg2 b2)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  exact u4x4 h.g0.c18 (neg2 b1) (neg2 b7) (neg2 b13) (neg2 b16)

theorem d2098 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 14 ∨ v 92 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b4 : ¬ v 4 := u4x0 h.g0.c111 (neg2 b6) (neg2 b14) (neg2 b15)
  have b20 : ¬ v 20 := u7x0 (d1985 v h) (neg2 b15) (neg2 b88) (neg2 b14) (neg2 b75) (neg2 b2) (neg2 b1)
  have b91 : ¬ v 91 := u5x0 (d2015 v h) (neg2 b51) (neg2 b15) (neg2 b53) (neg2 b6)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b85 : v 85 := u4x2 (d1986 v h) b20 (neg2 b80) b4
  exact u11x11 (d2005 v h) (neg2 b80) (neg2 b88) b138 b104 b121 (neg2 b75) (neg2 b14) (neg2 b85) b4 (neg2 b2) (neg2 b1)

theorem d2099 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 4 ∨ ¬ v 14 ∨ v 92 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b80 : ¬ v 80 := u11x0 (d2005 v h) (neg2 b88) b138 b104 b121 (neg2 b75) (neg2 b14) (neg2 b85) b4 (neg2 b2) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b57 : ¬ v 57 := u5x1 (d2021 v h) (neg2 b91) (neg2 b51) (neg2 b88) (neg2 b6)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b94 : ¬ v 94 := u4x1 (d2089 v h) (neg2 b91) (neg2 b53) (neg2 b51)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b63 : ¬ v 63 := u5x0 (d1931 v h) (neg2 b16) (neg2 b91) (neg2 b85) (neg2 b14)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25)
  have b95 : ¬ v 95 := u4x1 (d2004 v h) (neg2 b64) (neg2 b75) (neg2 b1)
  have b81 : ¬ v 81 := u5x0 (d2003 v h) (neg2 b58) b26 (neg2 b51) b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2100 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 87 ∨ v 4 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b57 : ¬ v 57 := u5x1 (d2021 v h) (neg2 b91) (neg2 b51) (neg2 b88) (neg2 b6)
  have b94 : ¬ v 94 := u4x1 (d2089 v h) (neg2 b91) (neg2 b53) (neg2 b51)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b26 : v 26 := u5x1 (d2041 v h) (neg2 b87) b94 (neg2 b51) b4
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  exact u4x4 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25) (neg2 b26)

theorem d2101 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 14 ∨ v 92 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : ¬ v 15 := u7x0 (d2098 v h) (neg2 b14) b92 b5 (neg2 b75) (neg2 b2) (neg2 b1)
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b85 : ¬ v 85 := u8x0 (d2099 v h) b4 (neg2 b14) b92 b5 (neg2 b75) (neg2 b2) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b91 : ¬ v 91 := u6x0 (d2100 v h) (neg2 b87) b4 (neg2 b75) (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b26 : ¬ v 26 := u8x0 (d1490 v h) (neg2 b2) (neg2 b20) (neg2 b80) (neg2 b88) b103 (neg2 b75) b15
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b94 : v 94 := u5x2 (d2041 v h) (neg2 b87) b26 (neg2 b51) b4
  have b55 : v 55 := u2x0 h.g2.c424 b56
  exact u5x5 (d2029 v h) (neg2 b94) (neg2 b21) (neg2 b55) (neg2 b51) (neg2 b6)

theorem d2102 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 53 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  exact u4x4 h.g0.c113 (neg2 b4) (neg2 b10) (neg2 b14) (neg2 b17)

theorem d2103 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 4 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  exact u2x2 h.g2.c425 b57 b58

theorem d2104 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 54 ∨ v 92 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b90 : ¬ v 90 := u8x1 (d2086 v h) b92 b138 b104 b121 (neg2 b75) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b15 : ¬ v 15 := u7x0 (d2098 v h) (neg2 b14) b92 b5 (neg2 b75) (neg2 b2) (neg2 b1)
  have b4 : v 4 := u7x0 (d2101 v h) (neg2 b14) b92 b5 (neg2 b75) (neg2 b2) (neg2 b1)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b87 : ¬ v 87 := u3x0 h.g3.c477 (neg2 b80) b20
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b94 : ¬ v 94 := u5x0 (d2102 v h) (neg2 b4) (neg2 b14) (neg2 b53) (neg2 b51)
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b9 : ¬ v 9 := u4x1 h.g0.c34 (neg2 b1) (neg2 b19) (neg2 b23)
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b26 : ¬ v 26 := u5x0 (d2103 v h) (neg2 b4) (neg2 b75) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b122 : ¬ v 122 := u3x0 h.g6.c754 (neg2 b81) b27
  have b139 : ¬ v 139 := u3x0 h.g6.c879 (neg2 b81) b27
  have b105 : ¬ v 105 := u3x0 h.g5.c629 (neg2 b81) b27
  exact u7x7 (d1426 v h) b54 b139 b105 b122 b5 b90 b15

theorem d2105 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 87 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b91 : ¬ v 91 := u6x0 (d2100 v h) (neg2 b87) b4 (neg2 b75) (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b94 : ¬ v 94 := u5x0 (d2029 v h) (neg2 b21) (neg2 b55) (neg2 b51) (neg2 b6)
  have b26 : v 26 := u5x1 (d2041 v h) (neg2 b87) b94 (neg2 b51) b4
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g1.c276 (neg2 b20) (neg2 b21) (neg2 b26)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  exact u2x2 h.g2.c425 b57 b58

theorem d2106 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 96 ∨ ¬ v 88 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b94 : ¬ v 94 := u4x1 (d2089 v h) (neg2 b91) (neg2 b53) (neg2 b51)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b64 : ¬ v 64 := u4x0 (d2004 v h) (neg2 b95) (neg2 b75) (neg2 b1)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g1.c190 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d2107 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 92 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b4 : v 4 := u6x0 (d2105 v h) (neg2 b87) b92 (neg2 b75) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u5x0 (d2103 v h) (neg2 b4) (neg2 b75) (neg2 b2) (neg2 b1)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b91 : ¬ v 91 := u6x0 (d2106 v h) b96 (neg2 b88) (neg2 b51) (neg2 b75) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20)
  have b56 : ¬ v 56 := u3x1 h.g2.c444 (neg2 b75) b19
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d2108 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b87 : ¬ v 87 := u5x0 (d2107 v h) b92 (neg2 b75) (neg2 b2) (neg2 b1)
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b54 : v 54 := u7x1 (d2104 v h) (neg2 b14) b92 b5 (neg2 b75) (neg2 b2) (neg2 b1)
  exact u3x3 h.g2.c443 (neg2 b75) (neg2 b54) b13

theorem d2109 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 92 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1947 v h) (neg2 b92) (neg2 b7) (neg2 b85) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1965 v h) (neg2 b7) (neg2 b92) (neg2 b85) (neg2 b2) (neg2 b1)
  have b62 : ¬ v 62 := u3x1 h.g2.c447 (neg2 b75) b37
  have b60 : ¬ v 60 := u3x1 h.g2.c446 (neg2 b75) b31
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b38 : v 38 := u3x2 h.g3.c464 (neg2 b85) (neg2 b61)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  exact u4x4 h.g2.c381 (neg2 b32) (neg2 b33) (neg2 b38) (neg2 b39)

theorem d2110 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 78 ∨ v 118 ∨ ¬ v 51 ∨ v 101 ∨ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b119 : v 119 := u7x1 (d1683 v h) b4 b101 b118 b135 (neg2 b78) (neg2 b51)
  exact u3x3 h.g5.c726 (neg2 b119) (neg2 b78) b4

theorem d2111 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 19 ∨ ¬ v 56 ∨ ¬ v 50 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  exact u4x4 h.g0.c34 (neg2 b1) (neg2 b9) (neg2 b19) (neg2 b23)

theorem d2112 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 92 ∨ ¬ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u4x4 h.g0.c93 (neg2 b1) (neg2 b7) (neg2 b43) (neg2 b46)

theorem d2113 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b51 : v 51 := u2x0 h.g2.c422 b52
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b85 : ¬ v 85 := u5x0 (d2109 v h) (neg2 b92) (neg2 b75) (neg2 b2) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b4 : v 4 := u6x0 (d2110 v h) (neg2 b78) b118 (neg2 b51) b101 b135
  have b26 : ¬ v 26 := u5x0 (d2103 v h) (neg2 b4) (neg2 b75) (neg2 b2) (neg2 b1)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : ¬ v 95 := u5x0 (d2111 v h) (neg2 b19) (neg2 b56) (neg2 b50) (neg2 b1)
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b64 : ¬ v 64 := u4x0 (d2112 v h) (neg2 b92) (neg2 b75) (neg2 b1)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g1.c191 (neg2 b6) (neg2 b10) (neg2 b45) (neg2 b47)

theorem d2114 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u3x1 h.g2.c442 (neg2 b75) b3
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b88 : v 88 := u4x0 (d2097 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b92 : ¬ v 92 := u4x0 (d2113 v h) (neg2 b75) (neg2 b2) (neg2 b1)
  have b87 : ¬ v 87 := u5x0 (d2107 v h) b92 (neg2 b75) (neg2 b2) (neg2 b1)
  have b5 : v 5 := u5x1 (d2108 v h) b92 (neg2 b75) (neg2 b2) (neg2 b1)
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b55 : ¬ v 55 := u5x0 (d977 v h) (neg2 b5) (neg2 b88) (neg2 b2) (neg2 b85)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b21 : ¬ v 21 := u6x0 (d1930 v h) (neg2 b85) (neg2 b75) (neg2 b5) (neg2 b2) (neg2 b1)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b121 : ¬ v 121 := u3x0 h.g5.c745 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : ¬ v 80 := u7x0 (d1523 v h) b104 b138 b121 b21 b15 (neg2 b53)
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2117 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 55 ∨ ¬ v 85 ∨ ¬ v 49 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u5x5 (d1125 v h) (neg2 b55) (neg2 b2) (neg2 b94) (neg2 b85) (neg2 b9)

theorem d2118 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 91 ∨ ¬ v 15 ∨ ¬ v 89 ∨ ¬ v 14 ∨ ¬ v 49 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b57 : ¬ v 57 := u5x1 (d2052 v h) (neg2 b91) (neg2 b26) (neg2 b49) (neg2 b2)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  exact u2x2 h.g2.c425 b57 b58

theorem d2119 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 4 ∨ ¬ v 89 ∨ ¬ v 51 ∨ ¬ v 14 ∨ ¬ v 49 ∨ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b15 : v 15 := u7x6 (d1427 v h) b139 b105 b122 b5 b103 b90
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b91 : v 91 := u12x1 (d1961 v h) (neg2 b85) b120 b103 b137 b100 b134 b117 (neg2 b89) b5 (neg2 b2) (neg2 b1)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b63 : ¬ v 63 := u4x2 (d1670 v h) (neg2 b91) (neg2 b85) (neg2 b49)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b94 : ¬ v 94 := u5x0 (d2117 v h) (neg2 b55) (neg2 b85) (neg2 b49) (neg2 b2)
  have b26 : ¬ v 26 := u7x0 (d2118 v h) (neg2 b91) (neg2 b15) (neg2 b89) (neg2 b14) (neg2 b49) (neg2 b2)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b81 : ¬ v 81 := u5x0 (d2003 v h) (neg2 b58) b26 (neg2 b51) b4
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g1.c266 (neg2 b15) (neg2 b17) (neg2 b45) (neg2 b47)

theorem d2120 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 86 ∨ v 4 ∨ ¬ v 15 ∨ ¬ v 89 ∨ ¬ v 14 ∨ ¬ v 49 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b26 : ¬ v 26 := u7x0 (d2118 v h) (neg2 b91) (neg2 b15) (neg2 b89) (neg2 b14) (neg2 b49) (neg2 b2)
  have b94 : v 94 := u4x1 (d2059 v h) (neg2 b86) b26 b4
  exact u9x9 (d2058 v h) (neg2 b94) (neg2 b91) (neg2 b89) b26 (neg2 b49) b101 b135 b118 b4

theorem d2121 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 89 ∨ ¬ v 51 ∨ ¬ v 14 ∨ ¬ v 49 ∨ v 5 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b15 : v 15 := u7x6 (d1427 v h) b139 b105 b122 b5 b103 b90
  have b78 : ¬ v 78 := u3x1 h.g3.c450 (neg2 b76) b3
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : ¬ v 85 := u9x0 (d2119 v h) b4 (neg2 b89) (neg2 b51) (neg2 b14) (neg2 b49) b5 (neg2 b2) (neg2 b1)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b91 : ¬ v 91 := u8x0 (d2120 v h) (neg2 b86) b4 (neg2 b15) (neg2 b89) (neg2 b14) (neg2 b49) (neg2 b2)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19) (neg2 b20)

theorem d2122 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 4 ∨ ¬ v 51 ∨ ¬ v 49 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u4x4 h.g0.c7 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d2123 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 21 ∨ ¬ v 56 ∨ ¬ v 19 ∨ ¬ v 80 ∨ ¬ v 54 ∨ ¬ v 15 ∨ ¬ v 77 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  have b9 : ¬ v 9 := u4x1 h.g0.c34 (neg2 b1) (neg2 b19) (neg2 b23)
  have b17 : ¬ v 17 := u4x1 h.g1.c206 (neg2 b15) (neg2 b21) (neg2 b23)
  have b96 : ¬ v 96 := u3x0 h.g4.c550 (neg2 b77) b9
  have b95 : ¬ v 95 := u3x0 h.g4.c544 (neg2 b54) b17
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2124 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 14 ∨ v 88 ∨ v 5 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b78 : ¬ v 78 := u3x1 h.g3.c450 (neg2 b76) b3
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b15 : v 15 := u7x6 (d1427 v h) b139 b105 b122 b5 b103 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b4 : v 4 := u9x0 (d2121 v h) (neg2 b89) (neg2 b51) (neg2 b14) (neg2 b49) b5 b92 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u7x4 (d1577 v h) (neg2 b15) (neg2 b14) (neg2 b4) (neg2 b2) (neg2 b77) (neg2 b49)
  have b86 : ¬ v 86 := u2x0 h.g3.c466 b52
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b91 : ¬ v 91 := u5x0 (d2122 v h) (neg2 b4) (neg2 b51) (neg2 b49) (neg2 b2)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b94 : v 94 := u9x0 (d2123 v h) (neg2 b21) (neg2 b56) (neg2 b19) (neg2 b80) (neg2 b54) (neg2 b15) (neg2 b77) (neg2 b1)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d2125 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 78 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 4 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b61 : ¬ v 61 := u5x0 (d1566 v h) (neg2 b74) (neg2 b1) (neg2 b91) (neg2 b49)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b117 : ¬ v 117 := u2x0 h.g5.c708 b61
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b100 : ¬ v 100 := u3x0 h.g4.c587 (neg2 b55) b20
  have b134 : ¬ v 134 := u3x0 h.g6.c837 (neg2 b55) b20
  exact u8x8 (d1805 v h) (neg2 b78) b135 b101 b118 b4 b134 b117 b100

theorem d2126 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 89 ∨ ¬ v 74 ∨ v 101 ∨ v 135 ∨ v 118 ∨ v 4 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b26 : v 26 := u10x3 (d2062 v h) (neg2 b94) (neg2 b89) (neg2 b74) (neg2 b49) b101 b135 b118 b4 (neg2 b1)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  exact u4x4 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25) (neg2 b26)

theorem d2127 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 4 ∨ ¬ v 52 ∨ ¬ v 14 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 49 ∨ v 88 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b53 : ¬ v 53 := u3x1 h.g2.c435 (neg2 b74) b13
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b91 : ¬ v 91 := u9x0 (d2125 v h) (neg2 b78) b101 b135 b118 b4 (neg2 b49) (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b90 : ¬ v 90 := u8x0 (d2033 v h) (neg2 b54) (neg2 b20) (neg2 b80) b103 b120 b137 (neg2 b14)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b94 : ¬ v 94 := u10x0 (d2126 v h) (neg2 b89) (neg2 b74) b101 b135 b118 b4 (neg2 b49) (neg2 b2) (neg2 b1)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  exact u4x4 h.g0.c131 (neg2 b6) (neg2 b10) (neg2 b21) (neg2 b23)

theorem d2128 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 91 ∨ ¬ v 86 ∨ v 4 ∨ ¬ v 52 ∨ ¬ v 14 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  have b53 : ¬ v 53 := u3x1 h.g3.c511 (neg2 b91) b16
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b94 : ¬ v 94 := u5x0 (d1559 v h) (neg2 b55) (neg2 b74) (neg2 b1) (neg2 b49)
  have b96 : v 96 := u7x1 (d1991 v h) (neg2 b91) (neg2 b86) (neg2 b54) (neg2 b74) (neg2 b14) (neg2 b1)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b57 : ¬ v 57 := u5x1 (d2052 v h) (neg2 b91) (neg2 b26) (neg2 b49) (neg2 b2)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b15 : ¬ v 15 := u6x1 (d1990 v h) (neg2 b81) (neg2 b86) (neg2 b90) (neg2 b14) b4
  have b6 : ¬ v 6 := u11x10 (d2050 v h) (neg2 b90) b25 (neg2 b26) b103 b120 b137 b13 (neg2 b14) (neg2 b52) b75
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  exact u10x10 (d1666 v h) (neg2 b90) b120 b103 (neg2 b1) (neg2 b58) b15 (neg2 b27) b6 b138 (neg2 b74)

theorem d2129 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 86 ∨ v 4 ∨ ¬ v 52 ∨ ¬ v 14 ∨ v 88 ∨ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  have b53 : ¬ v 53 := u3x1 h.g3.c511 (neg2 b91) b16
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b90 : ¬ v 90 := u12x0 (d2128 v h) (neg2 b91) (neg2 b86) b4 (neg2 b52) (neg2 b14) b103 b120 b137 (neg2 b49) (neg2 b2) (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b15 : ¬ v 15 := u8x3 (d2120 v h) (neg2 b91) (neg2 b86) b4 (neg2 b89) (neg2 b14) (neg2 b49) (neg2 b2)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b77 : ¬ v 77 := u5x3 (d1217 v h) b5 b15 (neg2 b49) (neg2 b54)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b31 : ¬ v 31 := u4x2 h.g0.c63 (neg2 b1) (neg2 b7) (neg2 b34)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  exact u3x3 h.g2.c438 (neg2 b74) (neg2 b59) b31

theorem d2130 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 14 ∨ v 88 ∨ v 5 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u7x0 (d2124 v h) (neg2 b14) b88 b5 b92 (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b87 : ¬ v 87 := u12x0 (d2127 v h) b4 (neg2 b52) (neg2 b14) b103 b120 b137 (neg2 b49) b88 b92 (neg2 b2) (neg2 b1)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b91 : ¬ v 91 := u9x0 (d2129 v h) (neg2 b86) b4 (neg2 b52) (neg2 b14) b88 b5 (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b63 : ¬ v 63 := u5x4 (d1860 v h) b19 b76 (neg2 b86) (neg2 b20)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b53 : ¬ v 53 := u3x1 h.g2.c435 (neg2 b74) b13
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b90 : ¬ v 90 := u8x0 (d2033 v h) (neg2 b54) (neg2 b20) (neg2 b80) b103 b120 b137 (neg2 b14)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  exact u4x4 h.g2.c321 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d2131 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 89 ∨ ¬ v 54 ∨ v 15 ∨ ¬ v 6 ∨ ¬ v 87 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u5x0 (d1648 v h) b15 (neg2 b89) (neg2 b81) (neg2 b54)
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  exact u4x4 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d2132 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 4 ∨ ¬ v 52 ∨ ¬ v 14 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 49 ∨ v 88 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b53 : ¬ v 53 := u3x1 h.g2.c435 (neg2 b74) b13
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b79 : ¬ v 79 := u8x0 (d1082 v h) b121 b138 b104 b120 b103 b15 b137
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b81 : ¬ v 81 := u7x0 (d2131 v h) (neg2 b89) (neg2 b54) b15 (neg2 b6) (neg2 b87) (neg2 b4)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b55 : ¬ v 55 := u5x1 (d1559 v h) (neg2 b94) (neg2 b74) (neg2 b1) (neg2 b49)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  exact u3x3 h.g3.c477 (neg2 b87) (neg2 b80) b20

theorem d2133 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 7 ∨ ¬ v 91 ∨ ¬ v 74 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u4x4 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b25) (neg2 b28)

theorem d2134 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 54 ∨ ¬ v 74 ∨ ¬ v 90 ∨ ¬ v 86 ∨ ¬ v 4 ∨ ¬ v 52 ∨ ¬ v 14 ∨ v 103 ∨ v 120 ∨ ¬ v 49 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b96 : v 96 := u7x1 (d1991 v h) (neg2 b91) (neg2 b86) (neg2 b54) (neg2 b74) (neg2 b14) (neg2 b1)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b57 : ¬ v 57 := u5x0 (d2133 v h) (neg2 b7) (neg2 b91) (neg2 b74) (neg2 b1)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b6 : ¬ v 6 := u4x1 h.g1.c141 (neg2 b4) (neg2 b26) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g1.c216 (neg2 b14) (neg2 b26) (neg2 b27)
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  exact u10x10 (d1666 v h) (neg2 b90) b120 b103 (neg2 b1) (neg2 b58) b15 (neg2 b27) b6 b138 (neg2 b74)

theorem d2135 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 86 ∨ ¬ v 4 ∨ ¬ v 52 ∨ v 13 ∨ ¬ v 14 ∨ v 103 ∨ v 120 ∨ v 137 ∨ ¬ v 49 ∨ v 92 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b53 : ¬ v 53 := u4x2 (d1697 v h) b13 (neg2 b79) b75
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b91 : ¬ v 91 := u12x0 (d2134 v h) (neg2 b54) (neg2 b74) (neg2 b90) (neg2 b86) (neg2 b4) (neg2 b52) (neg2 b14) b103 b120 (neg2 b49) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b20 : ¬ v 20 := u8x2 (d2033 v h) (neg2 b90) (neg2 b54) (neg2 b80) b103 b120 b137 (neg2 b14)
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b94 : ¬ v 94 := u5x0 (d1559 v h) (neg2 b55) (neg2 b74) (neg2 b1) (neg2 b49)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b17 : v 17 := u3x2 h.g4.c552 (neg2 b96) (neg2 b79)
  have b138 : v 138 := u7x2 (d1771 v h) (neg2 b96) b75 (neg2 b4) (neg2 b80) (neg2 b86) (neg2 b90)
  have b23 : v 23 := u3x2 h.g4.c553 (neg2 b96) (neg2 b80)
  have b15 : v 15 := u3x2 h.g6.c869 (neg2 b138) (neg2 b54)
  exact u4x4 h.g1.c206 (neg2 b15) (neg2 b17) (neg2 b21) (neg2 b23)

theorem d2136 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 88 ∨ v 5 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b51 : ¬ v 51 := u7x0 (d2124 v h) (neg2 b14) b88 b5 b92 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b4 : v 4 := u7x0 (d2130 v h) (neg2 b14) b88 b5 b92 (neg2 b2) (neg2 b1)
  have b87 : ¬ v 87 := u12x0 (d2132 v h) (neg2 b4) (neg2 b52) (neg2 b14) b103 b120 b137 (neg2 b49) b88 b92 (neg2 b2) (neg2 b1)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b90 : ¬ v 90 := u13x0 (d2135 v h) (neg2 b86) (neg2 b4) (neg2 b52) b13 (neg2 b14) b103 b120 b137 (neg2 b49) b92 b75 (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b64 : ¬ v 64 := u5x0 (d1649 v h) (neg2 b6) (neg2 b89) (neg2 b86) (neg2 b4)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b77 : ¬ v 77 := u5x3 (d1217 v h) b5 b15 (neg2 b49) (neg2 b54)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b81 : ¬ v 81 := u6x2 (d1659 v h) (neg2 b89) (neg2 b4) (neg2 b86) b135 (neg2 b52)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  exact u5x5 (d1847 v h) (neg2 b94) (neg2 b31) (neg2 b59) (neg2 b43) (neg2 b63)

theorem d2137 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 45 ∨ ¬ v 64 ∨ ¬ v 15 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g1.c266 (neg2 b15) (neg2 b17) (neg2 b45) (neg2 b47)

theorem d2138 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 86 ∨ v 4 ∨ v 14 ∨ v 88 ∨ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b79 : ¬ v 79 := u4x1 (d1929 v h) b14 (neg2 b51) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b78 : ¬ v 78 := u3x1 h.g3.c450 (neg2 b76) b3
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b15 : v 15 := u9x5 (d1170 v h) b5 b120 b103 b122 b105 (neg2 b49) (neg2 b77) (neg2 b54)
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b91 : v 91 := u12x1 (d1961 v h) (neg2 b85) b120 b103 b137 b100 b134 b117 (neg2 b89) b5 (neg2 b2) (neg2 b1)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b63 : ¬ v 63 := u4x2 (d1670 v h) (neg2 b91) (neg2 b85) (neg2 b49)
  have b94 : ¬ v 94 := u5x0 (d2117 v h) (neg2 b55) (neg2 b85) (neg2 b49) (neg2 b2)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b95 : ¬ v 95 := u5x0 (d2137 v h) (neg2 b45) (neg2 b64) (neg2 b15) (neg2 b54)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b58 : ¬ v 58 := u5x1 (d2003 v h) (neg2 b81) b26 (neg2 b51) b4
  exact u2x2 h.g2.c425 b57 b58

theorem d2139 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 4 ∨ v 88 ∨ v 5 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : ¬ v 14 := u6x0 (d2136 v h) b88 b5 b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u8x0 (d2138 v h) b86 b4 b14 b88 b5 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b79 : ¬ v 79 := u4x0 (d1889 v h) b85 b14 b4
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b91 : ¬ v 91 := u9x0 (d2125 v h) (neg2 b78) b101 b135 b118 b4 (neg2 b49) (neg2 b2) (neg2 b1)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b94 : ¬ v 94 := u10x0 (d2126 v h) (neg2 b89) (neg2 b74) b101 b135 b118 b4 (neg2 b49) (neg2 b2) (neg2 b1)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b23 : v 23 := u4x0 (d1780 v h) b94 (neg2 b56) (neg2 b80)
  exact u4x4 h.g0.c131 (neg2 b6) (neg2 b10) (neg2 b21) (neg2 b23)

theorem d2140 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 88 ∨ v 5 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : ¬ v 14 := u6x0 (d2136 v h) b88 b5 b92 (neg2 b2) (neg2 b1)
  have b86 : v 86 := u7x0 (d2139 v h) b4 b88 b5 b92 (neg2 b2) (neg2 b1)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b79 : ¬ v 79 := u4x2 (d1298 v h) b14 b4 (neg2 b86)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d2141 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 88 ∨ v 5 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u6x0 (d2140 v h) b88 b5 b92 (neg2 b2) (neg2 b1)
  have b14 : ¬ v 14 := u6x0 (d2136 v h) b88 b5 b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b53 : ¬ v 53 := u3x1 h.g3.c460 (neg2 b85) b14
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b91 : ¬ v 91 := u5x0 (d2122 v h) (neg2 b4) (neg2 b51) (neg2 b49) (neg2 b2)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b15 : v 15 := u5x1 (d1217 v h) b5 (neg2 b49) (neg2 b77) (neg2 b54)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b94 : v 94 := u9x0 (d2123 v h) (neg2 b21) (neg2 b56) (neg2 b19) (neg2 b80) (neg2 b54) (neg2 b15) (neg2 b77) (neg2 b1)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d2142 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 52 ∨ ¬ v 89 ∨ ¬ v 74 ∨ ¬ v 87 ∨ ¬ v 4 ∨ ¬ v 49 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b61 : ¬ v 61 := u5x0 (d1566 v h) (neg2 b74) (neg2 b1) (neg2 b91) (neg2 b49)
  have b94 : ¬ v 94 := u5x0 (d1559 v h) (neg2 b55) (neg2 b74) (neg2 b1) (neg2 b49)
  have b57 : ¬ v 57 := u5x0 (d2133 v h) (neg2 b7) (neg2 b91) (neg2 b74) (neg2 b1)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b39 : v 39 := u3x2 h.g3.c497 (neg2 b89) (neg2 b62)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b41 : ¬ v 41 := u4x3 h.g1.c176 (neg2 b6) (neg2 b10) (neg2 b39)
  have b26 : ¬ v 26 := u4x2 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b27)
  have b95 : ¬ v 95 := u3x0 h.g4.c547 (neg2 b62) b41
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2143 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 4 ∨ v 14 ∨ ¬ v 49 ∨ v 88 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b79 : ¬ v 79 := u3x1 h.g3.c476 (neg2 b87) b14
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b51 : ¬ v 51 := u3x1 h.g2.c434 (neg2 b74) b3
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b91 : ¬ v 91 := u8x0 (d2142 v h) (neg2 b52) (neg2 b89) (neg2 b74) (neg2 b87) (neg2 b4) (neg2 b49) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b56 : ¬ v 56 := u3x1 h.g3.c494 (neg2 b89) b21
  exact u2x2 h.g2.c424 b55 b56

theorem d2144 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 49 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  exact u4x4 h.g0.c18 (neg2 b1) (neg2 b7) (neg2 b13) (neg2 b16)

theorem d2145 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 49 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  exact u4x4 h.g0.c19 (neg2 b1) (neg2 b9) (neg2 b13) (neg2 b17)

theorem d2146 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 5 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b14 : ¬ v 14 := u6x0 (d2136 v h) b88 b5 b92 (neg2 b2) (neg2 b1)
  have b4 : v 4 := u6x0 (d2140 v h) b88 b5 b92 (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u6x0 (d2141 v h) b88 b5 b92 (neg2 b2) (neg2 b1)
  have b87 : ¬ v 87 := u8x0 (d2143 v h) (neg2 b4) b14 (neg2 b49) b88 b92 (neg2 b2) (neg2 b1)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b77 : ¬ v 77 := u3x1 h.g3.c500 (neg2 b90) b5
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b91 : ¬ v 91 := u5x0 (d2144 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b138 : ¬ v 138 := u5x0 (d1766 v h) (neg2 b80) (neg2 b86) (neg2 b53) (neg2 b90)
  have b96 : ¬ v 96 := u9x1 (d1767 v h) (neg2 b53) b75 b138 (neg2 b4) (neg2 b21) (neg2 b80) (neg2 b86) (neg2 b79)
  have b94 : ¬ v 94 := u5x0 (d2145 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b64 : ¬ v 64 := u7x0 (d1772 v h) b138 (neg2 b4) b94 (neg2 b80) (neg2 b86) (neg2 b90)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b60 : ¬ v 60 := u4x3 (d1364 v h) (neg2 b95) (neg2 b4) (neg2 b86)
  have b20 : ¬ v 20 := u4x3 (d1874 v h) b76 (neg2 b86) (neg2 b63)
  have b62 : ¬ v 62 := u5x0 (d1773 v h) (neg2 b10) (neg2 b95) (neg2 b86) (neg2 b4)
  have b101 : ¬ v 101 := u2x0 h.g4.c591 b60
  have b118 : ¬ v 118 := u2x0 h.g5.c716 b62
  exact u8x8 (d1774 v h) b20 b100 b134 b117 b118 b101 b135 (neg2 b80)

theorem d2147 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 102 ∨ v 119 ∨ v 20 ∨ v 136 ∨ ¬ v 15 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b4 : ¬ v 4 := u4x0 h.g0.c111 (neg2 b6) (neg2 b14) (neg2 b15)
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d2148 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 21 ∨ ¬ v 55 ∨ ¬ v 15 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  exact u4x4 h.g1.c206 (neg2 b15) (neg2 b17) (neg2 b21) (neg2 b23)

theorem d2149 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 52 ∨ ¬ v 4 ∨ ¬ v 50 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d2150 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b88 : v 88 := u5x0 (d2146 v h) b5 b92 (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b78 : ¬ v 78 := u3x1 h.g3.c450 (neg2 b76) b3
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b91 : ¬ v 91 := u10x0 (d1993 v h) b139 b105 b122 (neg2 b88) b75 b104 b121 b138 b5
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b84 : ¬ v 84 := u4x3 (d1140 v h) (neg2 b93) (neg2 b1) (neg2 b76)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b119 : ¬ v 119 := u3x0 h.g5.c728 (neg2 b80) b20
  have b102 : ¬ v 102 := u3x0 h.g4.c603 (neg2 b80) b20
  have b85 : ¬ v 85 := u7x0 (d2147 v h) b102 b119 b20 b136 (neg2 b15) (neg2 b88)
  have b86 : v 86 := u3x1 h.g3.c457 b85 b87
  have b4 : v 4 := u4x3 (d1986 v h) b20 (neg2 b80) b85
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b94 : ¬ v 94 := u5x0 (d2148 v h) (neg2 b21) (neg2 b55) (neg2 b15) (neg2 b53)
  have b95 : ¬ v 95 := u5x0 (d2149 v h) (neg2 b52) (neg2 b4) (neg2 b50) (neg2 b2)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b9 : v 9 := u3x2 h.g4.c550 (neg2 b96) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c553 (neg2 b96) (neg2 b80)
  exact u4x4 h.g0.c34 (neg2 b1) (neg2 b9) (neg2 b19) (neg2 b23)

theorem d2151 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 120 ∨ v 137 ∨ v 103 ∨ ¬ v 85 ∨ v 88 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b79 : ¬ v 79 := u6x0 (d2008 v h) b75 b13 (neg2 b85) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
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

theorem d2152 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 4 ∨ v 86 ∨ v 88 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b80 : ¬ v 80 := u8x0 (d1958 v h) (neg2 b76) (neg2 b85) b100 b134 b117 (neg2 b2) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b20 : v 20 := u3x2 h.g3.c461 (neg2 b85) (neg2 b55)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b14 : ¬ v 14 := u9x0 (d2151 v h) b120 b137 b103 (neg2 b85) b88 (neg2 b5) (neg2 b2) (neg2 b1)
  have b89 : ¬ v 89 := u10x4 (d1927 v h) b14 b74 (neg2 b91) b86 (neg2 b51) (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b79 : ¬ v 79 := u4x1 (d1929 v h) b14 (neg2 b51) b4
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  exact u2x2 h.g3.c499 (neg2 b90) b79

theorem d2153 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 86 ∨ v 88 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u7x0 (d2152 v h) b4 b86 b88 b92 (neg2 b2) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b51 : ¬ v 51 := u3x1 h.g2.c434 (neg2 b74) b3
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b91 : ¬ v 91 := u9x0 (d2125 v h) (neg2 b78) b101 b135 b118 b4 (neg2 b49) (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g2.c436 (neg2 b74) b19
  have b90 : ¬ v 90 := u3x0 h.g3.c502 (neg2 b80) b21
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  exact u3x3 h.g3.c494 (neg2 b89) (neg2 b56) b21

theorem d2154 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 14 ∨ v 120 ∨ v 103 ∨ v 137 ∨ ¬ v 85 ∨ v 86 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b15 : v 15 := u7x5 (d1887 v h) (neg2 b79) b86 b120 b103 b137 b14
  have b13 : v 13 := u6x2 (d2008 v h) (neg2 b79) b75 (neg2 b85) (neg2 b2) (neg2 b1)
  exact u4x4 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13) (neg2 b15)

theorem d2155 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 6 ∨ v 86 ∨ v 88 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b137 : ¬ v 137 := u3x0 h.g6.c860 (neg2 b51) b6
  have b103 : ¬ v 103 := u3x0 h.g4.c610 (neg2 b51) b6
  have b120 : ¬ v 120 := u3x0 h.g5.c735 (neg2 b51) b6
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b14 : ¬ v 14 := u9x0 (d2151 v h) b120 b137 b103 (neg2 b85) b88 (neg2 b5) (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u3x1 h.g3.c460 (neg2 b85) b14
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b79 : ¬ v 79 := u10x0 (d2154 v h) b14 b120 b103 b137 (neg2 b85) b86 (neg2 b5) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b43 : ¬ v 43 := u6x0 (d1910 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1911 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1912 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b15 : v 15 := u8x0 (d1123 v h) b139 b122 b120 b105 b103 b137 (neg2 b54)
  have b13 : ¬ v 13 := u4x2 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b15)
  have b115 : ¬ v 115 := u3x0 h.g5.c694 (neg2 b54) b13
  have b132 : ¬ v 132 := u3x0 h.g6.c819 (neg2 b54) b13
  have b98 : ¬ v 98 := u3x0 h.g4.c569 (neg2 b54) b13
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d2156 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 88 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b4 : v 4 := u6x0 (d2153 v h) b86 b88 b92 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b85 : ¬ v 85 := u7x0 (d2155 v h) b6 b86 b88 (neg2 b5) (neg2 b2) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  have b90 : ¬ v 90 := u3x0 h.g3.c501 (neg2 b78) b6
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b51 : ¬ v 51 := u3x1 h.g2.c434 (neg2 b74) b3
  have b52 : ¬ v 52 := u3x1 h.g3.c493 (neg2 b89) b6
  exact u2x2 h.g2.c422 b51 b52

theorem d2157 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 85 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : ¬ v 53 := u3x1 h.g3.c460 (neg2 b85) b14
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  exact u2x2 h.g2.c423 b53 b54

theorem d2158 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 86 ∨ v 88 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b14 : v 14 := u3x0 (d2157 v h) (neg2 b85) (neg2 b86)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b79 : ¬ v 79 := u6x0 (d2008 v h) b75 b13 (neg2 b85) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b43 : ¬ v 43 := u6x0 (d1910 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1911 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1912 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b101 : ¬ v 101 := u2x0 h.g4.c591 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b6)
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  exact u9x9 (d1913 v h) (neg2 b76) b31 b37 b43 b101 b135 b118 (neg2 b51) b4

theorem d2159 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 4 ∨ ¬ v 86 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b53 : ¬ v 53 := u4x2 (d1697 v h) b13 (neg2 b79) b75
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b55 : ¬ v 55 := u9x0 (d1555 v h) (neg2 b74) (neg2 b1) b105 b122 b139 b15 (neg2 b54) (neg2 b5)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  exact u3x3 h.g3.c502 (neg2 b90) (neg2 b80) b21

theorem d2160 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 89 ∨ v 4 ∨ ¬ v 86 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b94 : ¬ v 94 := u10x0 (d2126 v h) (neg2 b89) (neg2 b74) b101 b135 b118 b4 (neg2 b49) (neg2 b2) (neg2 b1)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b57 : ¬ v 57 := u3x1 h.g2.c437 (neg2 b74) b25
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  exact u2x2 h.g2.c425 b57 b58

theorem d2162 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g1.c163 (neg2 b8) (neg2 b10) (neg2 b34) (neg2 b35)

theorem d2163 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 89 ∨ v 4 ∨ ¬ v 86 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u7x0 (d2160 v h) (neg2 b89) b4 (neg2 b86) (neg2 b5) (neg2 b2) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b81 : ¬ v 81 := u3x1 h.g3.c453 (neg2 b76) b25
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2164 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 76 ∨ v 138 ∨ v 121 ∨ v 104 ∨ ¬ v 89 ∨ ¬ v 5 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : ¬ v 19 := u4x2 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b21)
  exact u3x3 h.g3.c452 (neg2 b76) (neg2 b80) b19

theorem d2165 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 88 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u5x0 (d2156 v h) b88 b92 (neg2 b2) (neg2 b1)
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u6x0 (d2159 v h) b4 (neg2 b86) b92 (neg2 b2) (neg2 b1)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b74 : ¬ v 74 := u7x0 (d2160 v h) (neg2 b89) b4 (neg2 b86) (neg2 b5) (neg2 b2) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b94 : v 94 := u7x0 (d2163 v h) (neg2 b89) b4 (neg2 b86) (neg2 b5) (neg2 b2) (neg2 b1)
  have b91 : v 91 := u9x0 (d2164 v h) (neg2 b76) b138 b121 b104 (neg2 b89) (neg2 b5) b92 (neg2 b1)
  have b63 : ¬ v 63 := u4x3 (d1825 v h) (neg2 b59) (neg2 b94) (neg2 b91)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  exact u4x4 h.g0.c96 (neg2 b2) (neg2 b5) (neg2 b44) (neg2 b45)

theorem d2166 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 90 ∨ ¬ v 86 ∨ ¬ v 5 ∨ v 92 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  exact u3x3 h.g3.c502 (neg2 b90) (neg2 b80) b21

theorem d2167 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 55 ∨ ¬ v 90 ∨ v 104 ∨ v 121 ∨ v 138 ∨ ¬ v 86 ∨ v 88 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b33 : ¬ v 33 := u5x0 (d1558 v h) (neg2 b86) (neg2 b74) (neg2 b5) (neg2 b1)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b61 : ¬ v 61 := u5x0 (d1566 v h) (neg2 b74) (neg2 b1) (neg2 b91) (neg2 b49)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b120 : ¬ v 120 := u2x0 h.g5.c733 b61
  have b39 : ¬ v 39 := u6x0 (d1393 v h) (neg2 b7) (neg2 b91) (neg2 b2) (neg2 b5) (neg2 b86)
  have b84 : ¬ v 84 := u8x0 (d1392 v h) b88 (neg2 b90) (neg2 b7) (neg2 b91) (neg2 b2) (neg2 b5) (neg2 b86)
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b71 : ¬ v 71 := u4x0 h.g4.c607 b103 b104 b105
  have b73 : ¬ v 73 := u4x0 h.g6.c857 b137 b138 b139
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b72 : v 72 := u3x1 h.g2.c431 b71 b73
  exact u4x4 h.g5.c732 (neg2 b72) b120 b121 b122

theorem d2168 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 79 ∨ v 6 ∨ ¬ v 86 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b14 : ¬ v 14 := u4x3 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b13)
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b53 : ¬ v 53 := u6x2 (d1858 v h) b6 b15 b121 (neg2 b79) (neg2 b52)
  exact u2x2 h.g2.c423 b53 b54

theorem d2169 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u5x0 (d2156 v h) b88 b92 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b4 : v 4 := u5x0 (d2165 v h) b88 b92 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b55 : v 55 := u6x0 (d2166 v h) (neg2 b90) (neg2 b86) (neg2 b5) b92 (neg2 b2)
  have b13 : ¬ v 13 := u7x0 (d2168 v h) (neg2 b79) b6 (neg2 b86) (neg2 b5) (neg2 b2) (neg2 b1)
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b91 : ¬ v 91 := u12x1 (d2167 v h) (neg2 b74) (neg2 b55) (neg2 b90) b104 b121 b138 (neg2 b86) b88 (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : ¬ v 80 := u3x1 h.g3.c502 (neg2 b90) b21
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2170 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 86 ∨ ¬ v 53 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b14 : v 14 := u4x0 (d1691 v h) (neg2 b79) (neg2 b53) b86
  exact u4x4 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b13) (neg2 b14)

theorem d2171 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 4 ∨ v 86 ∨ ¬ v 88 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b63 : ¬ v 63 := u4x0 (d1631 v h) (neg2 b88) (neg2 b1) (neg2 b74)
  have b51 : ¬ v 51 := u3x1 h.g2.c434 (neg2 b74) b3
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b134 : ¬ v 134 := u2x0 h.g6.c833 b63
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b14 : ¬ v 14 := u4x3 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b13)
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b100 : ¬ v 100 := u3x0 h.g4.c586 (neg2 b53) b14
  have b117 : ¬ v 117 := u3x0 h.g5.c711 (neg2 b53) b14
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  exact u8x8 (d1805 v h) (neg2 b78) b135 b101 b118 b4 b134 b117 b100

theorem d2172 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 86 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b88 : v 88 := u4x0 (d2169 v h) b92 (neg2 b2) (neg2 b1)
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u6x0 (d2171 v h) b4 b86 (neg2 b88) (neg2 b2) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b78 : ¬ v 78 := u3x1 h.g3.c450 (neg2 b76) b3
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b55 : ¬ v 55 := u5x0 (d977 v h) (neg2 b5) (neg2 b88) (neg2 b2) (neg2 b85)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b91 : ¬ v 91 := u2x0 h.g3.c508 b55
  have b80 : ¬ v 80 := u8x0 (d1958 v h) (neg2 b76) (neg2 b85) b100 b134 b117 (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2173 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u4x0 (d2169 v h) b92 (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b4 : v 4 := u5x0 (d2172 v h) b86 b92 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b51 : ¬ v 51 := u3x1 h.g3.c485 (neg2 b88) b6
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b15 : v 15 := u7x1 (d1941 v h) (neg2 b78) b104 b121 b89 b138 b6
  exact u4x4 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13) (neg2 b15)

theorem d2174 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 4 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b88 : v 88 := u4x0 (d2169 v h) b92 (neg2 b2) (neg2 b1)
  have b86 : v 86 := u4x0 (d2173 v h) b92 (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1936 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b63 : ¬ v 63 := u4x0 (d1631 v h) (neg2 b88) (neg2 b1) (neg2 b74)
  have b33 : ¬ v 33 := u5x0 (d1558 v h) (neg2 b86) (neg2 b74) (neg2 b5) (neg2 b1)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b91 : ¬ v 91 := u5x0 (d2144 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b45 : ¬ v 45 := u4x3 h.g0.c96 (neg2 b2) (neg2 b5) (neg2 b44)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b104 : ¬ v 104 := u3x0 h.g5.c623 (neg2 b64) b45
  exact u10x10 (d1915 v h) (neg2 b80) b15 (neg2 b86) (neg2 b53) b104 b121 b138 (neg2 b5) b4 (neg2 b2)

theorem d2175 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 4 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u5x0 (d2174 v h) b4 b92 (neg2 b2) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b88 : v 88 := u4x0 (d2169 v h) b92 (neg2 b2) (neg2 b1)
  have b86 : v 86 := u4x0 (d2173 v h) b92 (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1937 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1936 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b7 : ¬ v 7 := u7x3 (d1916 v h) (neg2 b91) (neg2 b86) (neg2 b88) (neg2 b5) b4 (neg2 b2)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b49 : ¬ v 49 := u3x1 h.g3.c509 (neg2 b91) b7
  have b19 : ¬ v 19 := u4x2 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b21)
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b97 : ¬ v 97 := u3x0 h.g4.c562 (neg2 b55) b19
  have b114 : ¬ v 114 := u3x0 h.g5.c687 (neg2 b55) b19
  have b100 : ¬ v 100 := u3x0 h.g4.c587 (neg2 b55) b20
  have b134 : ¬ v 134 := u3x0 h.g6.c837 (neg2 b55) b20
  have b117 : ¬ v 117 := u3x0 h.g5.c712 (neg2 b55) b20
  exact u15x15 (d1942 v h) (neg2 b76) b117 b100 b134 (neg2 b50) b97 b114 b37 b31 (neg2 b88) (neg2 b86) (neg2 b52) (neg2 b5) b4 (neg2 b1)

theorem d2176 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u4x0 (d2173 v h) b92 (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u5x0 (d2174 v h) b4 b92 (neg2 b2) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b91 : ¬ v 91 := u5x0 (d2175 v h) b4 b92 (neg2 b2) (neg2 b1)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19) (neg2 b20)

theorem d2177 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 104 ∨ v 121 ∨ v 138 ∨ v 37 ∨ v 31 ∨ ¬ v 88 ∨ ¬ v 5 ∨ v 92 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b63 : ¬ v 63 := u4x0 (d1631 v h) (neg2 b88) (neg2 b1) (neg2 b74)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b59 : ¬ v 59 := u3x1 h.g2.c438 (neg2 b74) b31
  have b61 : ¬ v 61 := u3x1 h.g2.c439 (neg2 b74) b37
  have b131 : ¬ v 131 := u2x0 h.g6.c808 b63
  have b15 : ¬ v 15 := u4x3 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b13)
  have b91 : ¬ v 91 := u5x0 (d2144 v h) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)
  have b97 : ¬ v 97 := u2x0 h.g4.c558 b59
  have b114 : ¬ v 114 := u2x0 h.g5.c683 b61
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u6x0 (d1305 v h) b97 (neg2 b80) b131 b114 (neg2 b74)
  have b21 : v 21 := u7x4 (d1523 v h) (neg2 b80) b104 b138 b121 b15 (neg2 b53)
  exact u4x4 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b19) (neg2 b21)

theorem d2178 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u4x0 (d2173 v h) b92 (neg2 b2) (neg2 b1)
  have b88 : v 88 := u4x0 (d2169 v h) b92 (neg2 b2) (neg2 b1)
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b63 : ¬ v 63 := u3x1 h.g3.c490 (neg2 b88) b45
  exact u2x2 h.g2.c428 b63 b64

theorem d2179 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b5 : v 5 := u4x0 (d2150 v h) b92 (neg2 b2) (neg2 b1)
  have b88 : v 88 := u4x0 (d2169 v h) b92 (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b86 : v 86 := u4x0 (d2173 v h) b92 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b31 : ¬ v 31 := u6x0 (d1936 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1937 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u3x0 h.g6.c818 (neg2 b52) b3
  have b98 : ¬ v 98 := u3x0 h.g4.c568 (neg2 b52) b3
  have b115 : ¬ v 115 := u3x0 h.g5.c693 (neg2 b52) b3
  have b4 : v 4 := u4x0 (d2176 v h) b92 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b74 : ¬ v 74 := u10x0 (d2177 v h) b104 b121 b138 b37 b31 (neg2 b88) (neg2 b5) b92 (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b105 : ¬ v 105 := u2x0 h.g5.c624 b82
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b43 : ¬ v 43 := u4x0 (d2178 v h) b92 (neg2 b2) (neg2 b1)
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b13 : ¬ v 13 := u4x2 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b15)
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b67 : ¬ v 67 := u4x0 h.g6.c807 b131 b132 b133
  have b66 : ¬ v 66 := u4x0 h.g5.c682 b114 b115 b116
  have b65 : ¬ v 65 := u4x0 h.g4.c557 b97 b98 b99
  exact u3x3 h.g2.c429 b65 b66 b67

theorem d2180 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 8 ∨ v 103 ∨ v 120 ∨ v 137 ∨ v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u5x2 (d2170 v h) (neg2 b79) b86 (neg2 b2) (neg2 b1)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b15 : ¬ v 15 := u4x2 h.g0.c115 (neg2 b6) (neg2 b8) (neg2 b16)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d2181 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 89 ∨ ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  exact u4x4 h.g1.c145 (neg2 b6) (neg2 b8) (neg2 b27) (neg2 b28)

theorem d2182 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 26 ∨ ¬ v 57 ∨ ¬ v 52 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  exact u7x7 (d1803 v h) b26 (neg2 b57) b135 b118 b4 b101 b86

theorem d2183 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 94 ∨ ¬ v 74 ∨ ¬ v 49 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  exact u5x5 (d2145 v h) (neg2 b94) (neg2 b13) (neg2 b53) (neg2 b49) (neg2 b1)

theorem d2184 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 4 ∨ ¬ v 89 ∨ ¬ v 6 ∨ ¬ v 74 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : ¬ v 37 := u4x2 h.g0.c76 (neg2 b1) (neg2 b2) (neg2 b38)
  have b39 : ¬ v 39 := u4x3 h.g1.c171 (neg2 b4) (neg2 b6) (neg2 b38)
  have b61 : ¬ v 61 := u3x1 h.g2.c439 (neg2 b74) b37
  have b62 : ¬ v 62 := u3x1 h.g3.c497 (neg2 b89) b39
  exact u2x2 h.g2.c427 b61 b62

theorem d2185 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 4 ∨ ¬ v 9 ∨ v 95 ∨ ¬ v 87 ∨ ¬ v 52 ∨ v 86 ∨ ¬ v 92 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b44 : v 44 := u3x2 h.g3.c481 (neg2 b87) (neg2 b84)
  have b63 : ¬ v 63 := u6x1 (d1529 v h) (neg2 b84) b86 (neg2 b9) b95 (neg2 b2)
  have b64 : ¬ v 64 := u5x2 (d1269 v h) (neg2 b92) (neg2 b44) (neg2 b4) (neg2 b52)
  exact u2x2 h.g2.c428 b63 b64

theorem d2186 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 88 ∨ v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b77 : ¬ v 77 := u7x0 (d2070 v h) b103 b120 b137 b88 (neg2 b92) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b51 : ¬ v 51 := u3x1 h.g2.c434 (neg2 b74) b3
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b79 : ¬ v 79 := u9x0 (d2180 v h) (neg2 b6) (neg2 b8) b103 b120 b137 b86 (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b15 : ¬ v 15 := u4x2 h.g0.c115 (neg2 b6) (neg2 b8) (neg2 b16)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b58 : ¬ v 58 := u5x0 (d2181 v h) (neg2 b89) (neg2 b6) (neg2 b8) (neg2 b92)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b4 : v 4 := u5x0 (d2182 v h) b26 (neg2 b57) (neg2 b52) b86
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  have b38 : ¬ v 38 := u7x0 (d2184 v h) (neg2 b4) (neg2 b89) (neg2 b6) (neg2 b74) (neg2 b2) (neg2 b1)
  have b83 : ¬ v 83 := u3x1 h.g3.c480 (neg2 b87) b38
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b122 : ¬ v 122 := u2x0 h.g6.c749 b83
  have b84 : ¬ v 84 := u9x0 (d2185 v h) (neg2 b4) (neg2 b9) b95 (neg2 b87) (neg2 b52) b86 (neg2 b92) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b139 : ¬ v 139 := u2x0 h.g6.c874 b84
  have b70 : ¬ v 70 := u4x0 h.g6.c832 b134 b135 b136
  have b105 : v 105 := u8x4 (d1123 v h) b15 b139 b122 b120 b103 b137 (neg2 b54)
  have b102 : v 102 := u7x6 (d1187 v h) b26 b70 b101 b118 (neg2 b57) b119
  have b82 : v 82 := u2x1 h.g5.c624 (neg2 b105)
  have b33 : ¬ v 33 := u9x2 (d1429 v h) (neg2 b87) (neg2 b102) b138 b104 b121 b120 b137 b103
  have b32 : v 32 := u3x2 h.g3.c479 (neg2 b87) (neg2 b82)
  have b60 : ¬ v 60 := u3x1 h.g3.c496 (neg2 b89) b33
  have b31 : ¬ v 31 := u4x2 h.g0.c61 (neg2 b1) (neg2 b2) (neg2 b32)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  exact u3x3 h.g2.c438 (neg2 b74) (neg2 b59) b31

theorem d2187 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 51 ∨ ¬ v 76 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b13 : v 13 := u3x2 h.g3.c451 (neg2 b76) (neg2 b79)
  exact u4x4 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b13) (neg2 b14)

theorem d2188 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 4 ∨ v 88 ∨ v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u5x0 (d2186 v h) b88 b86 (neg2 b2) (neg2 b1)
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b78 : ¬ v 78 := u3x1 h.g3.c450 (neg2 b76) b3
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b79 : ¬ v 79 := u6x0 (d2187 v h) (neg2 b51) (neg2 b76) b4 (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b43 : ¬ v 43 := u6x0 (d1910 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1911 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1912 v h) (neg2 b85) (neg2 b89) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : v 21 := u3x2 h.g3.c494 (neg2 b89) (neg2 b56)
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b19 : ¬ v 19 := u4x2 h.g0.c32 (neg2 b1) (neg2 b5) (neg2 b21)
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  exact u8x8 (d2012 v h) b19 b133 b99 b116 (neg2 b56) b97 b114 b131

theorem d2189 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 85 ∨ ¬ v 52 ∨ v 4 ∨ v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u5x2 (d2170 v h) (neg2 b79) b86 (neg2 b2) (neg2 b1)
  have b14 : v 14 := u4x2 (d1889 v h) (neg2 b79) b85 b4
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b26 : ¬ v 26 := u7x2 (d2043 v h) (neg2 b79) (neg2 b14) (neg2 b92) b75 (neg2 b2) (neg2 b1)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b57 : ¬ v 57 := u5x2 (d2182 v h) b4 b26 (neg2 b52) b86
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b17 : ¬ v 17 := u4x3 h.g0.c118 (neg2 b8) (neg2 b10) (neg2 b16)
  exact u3x3 h.g4.c544 (neg2 b95) (neg2 b54) b17

theorem d2190 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 88 ∨ v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u5x0 (d2186 v h) b88 b86 (neg2 b2) (neg2 b1)
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b76 : ¬ v 76 := u6x0 (d2188 v h) b4 b88 b86 (neg2 b2) (neg2 b1)
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b51 : ¬ v 51 := u3x1 h.g2.c434 (neg2 b74) b3
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b79 : ¬ v 79 := u7x0 (d2189 v h) b85 (neg2 b52) b4 b86 (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b58 : ¬ v 58 := u5x0 (d2181 v h) (neg2 b89) (neg2 b6) (neg2 b8) (neg2 b92)
  have b25 : ¬ v 25 := u10x0 (d1892 v h) b101 b135 b118 b86 (neg2 b89) (neg2 b5) b4 (neg2 b2) (neg2 b1)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  exact u3x3 h.g2.c437 (neg2 b74) (neg2 b57) b25

theorem d2191 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b5 : v 5 := u5x0 (d2186 v h) b88 b86 (neg2 b2) (neg2 b1)
  have b4 : v 4 := u5x0 (d2190 v h) b88 b86 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b85 : ¬ v 85 := u7x0 (d2155 v h) b6 b86 b88 (neg2 b5) (neg2 b2) (neg2 b1)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  have b90 : ¬ v 90 := u3x0 h.g3.c501 (neg2 b78) b6
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b51 : ¬ v 51 := u3x1 h.g2.c434 (neg2 b74) b3
  have b52 : ¬ v 52 := u3x1 h.g3.c493 (neg2 b89) b6
  exact u2x2 h.g2.c422 b51 b52

theorem d2192 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u4x0 (d2191 v h) b86 (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b121 : ¬ v 121 := u3x0 h.g5.c742 (neg2 b50) b5
  have b104 : ¬ v 104 := u3x0 h.g5.c617 (neg2 b50) b5
  have b138 : ¬ v 138 := u3x0 h.g6.c867 (neg2 b50) b5
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b78 : ¬ v 78 := u3x1 h.g3.c450 (neg2 b76) b3
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b37 : ¬ v 37 := u6x0 (d1947 v h) (neg2 b92) (neg2 b7) (neg2 b85) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1965 v h) (neg2 b7) (neg2 b92) (neg2 b85) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u6x0 (d2011 v h) (neg2 b7) (neg2 b92) (neg2 b85) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b26 : ¬ v 26 := u7x0 (d2046 v h) (neg2 b14) (neg2 b15) (neg2 b7) (neg2 b88) (neg2 b92) (neg2 b2)
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b4 : ¬ v 4 := u4x0 h.g0.c111 (neg2 b6) (neg2 b14) (neg2 b15)
  have b57 : ¬ v 57 := u3x1 h.g3.c462 (neg2 b85) b26
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b58 : v 58 := u2x1 h.g2.c425 b57
  exact u7x7 (d2040 v h) (neg2 b58) b102 b26 (neg2 b51) b119 b4 b136

theorem d2193 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 85 ∨ ¬ v 76 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b37 : ¬ v 37 := u6x0 (d1947 v h) (neg2 b92) (neg2 b7) (neg2 b85) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1965 v h) (neg2 b7) (neg2 b92) (neg2 b85) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u6x0 (d2011 v h) (neg2 b7) (neg2 b92) (neg2 b85) (neg2 b2) (neg2 b1)
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b84 : ¬ v 84 := u3x1 h.g3.c456 (neg2 b76) b43
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b19 : v 19 := u8x0 (d2012 v h) b133 b99 b116 (neg2 b56) b97 b114 b131
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b19)
  have b101 : ¬ v 101 := u3x0 h.g4.c595 (neg2 b56) b20
  have b118 : ¬ v 118 := u3x0 h.g5.c720 (neg2 b56) b20
  have b135 : ¬ v 135 := u3x0 h.g6.c845 (neg2 b56) b20
  exact u8x8 (d1134 v h) b4 b119 b136 b102 b118 b101 b135 (neg2 b51)

theorem d2194 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 85 ∨ ¬ v 5 ∨ ¬ v 88 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b26 : v 26 := u3x2 h.g3.c462 (neg2 b85) (neg2 b57)
  exact u4x4 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d2195 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u4x0 (d2192 v h) b86 (neg2 b2) (neg2 b1)
  have b88 : v 88 := u4x0 (d2191 v h) b86 (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b79 : ¬ v 79 := u5x0 (d2170 v h) b86 (neg2 b53) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u6x0 (d2171 v h) b4 b86 (neg2 b88) (neg2 b2) (neg2 b1)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b78 : ¬ v 78 := u3x1 h.g3.c450 (neg2 b76) b3
  have b87 : ¬ v 87 := u2x0 h.g3.c474 b78
  have b85 : v 85 := u3x0 h.g3.c457 b86 b87
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b7 : ¬ v 7 := u6x0 (d2193 v h) (neg2 b85) (neg2 b76) b4 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b63 : ¬ v 63 := u4x2 (d1696 v h) (neg2 b88) (neg2 b85) (neg2 b49)
  have b59 : ¬ v 59 := u4x2 (d1042 v h) (neg2 b85) (neg2 b88) (neg2 b49)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b95 : ¬ v 95 := u5x0 (d1723 v h) (neg2 b34) (neg2 b60) (neg2 b46) (neg2 b64)
  have b57 : ¬ v 57 := u5x0 (d2194 v h) (neg2 b85) (neg2 b5) (neg2 b88) (neg2 b2)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b26 : ¬ v 26 := u7x4 (d1469 v h) (neg2 b5) (neg2 b2) b90 (neg2 b58) (neg2 b81) (neg2 b14)
  exact u5x5 (d2003 v h) (neg2 b81) (neg2 b58) b26 (neg2 b51) b4

theorem d2196 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u3x0 (d2072 v h) (neg2 b2) (neg2 b1)
  have b88 : v 88 := u4x0 (d2191 v h) b86 (neg2 b2) (neg2 b1)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b5 : v 5 := u4x0 (d2192 v h) b86 (neg2 b2) (neg2 b1)
  have b4 : v 4 := u4x0 (d2195 v h) b86 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b51 : ¬ v 51 := u3x1 h.g3.c485 (neg2 b88) b6
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  have b15 : v 15 := u7x1 (d1941 v h) (neg2 b78) b104 b121 b89 b138 b6
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b13 : ¬ v 13 := u4x2 h.g0.c17 (neg2 b1) (neg2 b5) (neg2 b15)
  exact u3x3 h.g2.c435 (neg2 b74) (neg2 b53) b13

theorem d2197 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 88 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u3x0 (d2196 v h) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  have b77 : ¬ v 77 := u7x0 (d2070 v h) b103 b120 b137 b88 (neg2 b92) b5
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b63 : ¬ v 63 := u4x2 (d1874 v h) b76 (neg2 b86) (neg2 b20)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b25)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b4 : ¬ v 4 := u5x3 (d1269 v h) (neg2 b92) (neg2 b44) (neg2 b64) (neg2 b52)
  have b60 : ¬ v 60 := u5x0 (d1444 v h) (neg2 b86) (neg2 b46) (neg2 b92) (neg2 b44)
  have b94 : v 94 := u4x1 (d2059 v h) (neg2 b86) b26 b4
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g0.c64 (neg2 b1) (neg2 b9) (neg2 b31) (neg2 b35)

theorem d2198 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 88 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b86 : v 86 := u3x0 (d2196 v h) (neg2 b2) (neg2 b1)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b5 : v 5 := u4x0 (d2197 v h) b88 (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b89 : ¬ v 89 := u3x0 h.g3.c494 (neg2 b56) b21
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b13 : ¬ v 13 := u4x2 h.g0.c16 (neg2 b1) (neg2 b2) (neg2 b14)
  have b26 : ¬ v 26 := u7x2 (d2043 v h) (neg2 b79) (neg2 b14) (neg2 b92) b75 (neg2 b2) (neg2 b1)
  have b76 : ¬ v 76 := u3x0 h.g3.c451 (neg2 b79) b13
  have b100 : ¬ v 100 := u3x0 h.g4.c588 (neg2 b57) b26
  have b117 : ¬ v 117 := u3x0 h.g5.c713 (neg2 b57) b26
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  have b94 : v 94 := u4x1 (d2059 v h) (neg2 b86) b26 b4
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b33 : ¬ v 33 := u5x0 (d1558 v h) (neg2 b86) (neg2 b74) (neg2 b5) (neg2 b1)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u12x12 (d1381 v h) (neg2 b90) (neg2 b9) (neg2 b94) b95 b134 b117 b100 (neg2 b2) b4 (neg2 b5) b33 (neg2 b86)

theorem d2199 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b86 : v 86 := u3x0 (d2196 v h) (neg2 b2) (neg2 b1)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b5 : v 5 := u4x0 (d2197 v h) b88 (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b85 : ¬ v 85 := u6x0 (d2158 v h) (neg2 b86) b88 (neg2 b5) (neg2 b2) (neg2 b1)
  have b89 : ¬ v 89 := u3x0 h.g3.c494 (neg2 b56) b21
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b4 : v 4 := u4x0 (d2198 v h) b88 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b13 : ¬ v 13 := u7x0 (d2168 v h) (neg2 b79) b6 (neg2 b86) (neg2 b5) (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u4x2 (d1697 v h) b13 (neg2 b79) b75
  have b14 : ¬ v 14 := u7x3 (d1997 v h) (neg2 b90) b75 b13 (neg2 b92) b85 b6
  have b54 : v 54 := u2x1 h.g2.c423 b53
  exact u3x3 h.g3.c468 (neg2 b86) (neg2 b54) b14

theorem d2201 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 7 ∨ ¬ v 86 ∨ ¬ v 92 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  exact u4x4 h.g0.c97 (neg2 b2) (neg2 b7) (neg2 b44) (neg2 b46)

theorem d2202 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 63 ∨ ¬ v 15 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  exact u5x5 (d1807 v h) (neg2 b63) (neg2 b15) (neg2 b88) (neg2 b17) (neg2 b94)

theorem d2203 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b88 : v 88 := u3x0 (d2199 v h) (neg2 b2) (neg2 b1)
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u3x0 (d2196 v h) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b95 : ¬ v 95 := u2x0 h.g4.c541 b58
  have b52 : v 52 := u2x1 h.g3.c466 (neg2 b86)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b4 : ¬ v 4 := u4x2 h.g0.c7 (neg2 b2) (neg2 b7) (neg2 b8)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b90 : ¬ v 90 := u3x0 h.g3.c500 (neg2 b77) b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b139 : ¬ v 139 := u3x0 h.g6.c875 (neg2 b77) b5
  have b54 : ¬ v 54 := u5x0 (d1584 v h) (neg2 b77) (neg2 b92) (neg2 b86) (neg2 b7)
  have b15 : v 15 := u7x6 (d1426 v h) b54 b139 b105 b122 b5 b90
  have b64 : ¬ v 64 := u5x0 (d2201 v h) (neg2 b7) (neg2 b86) (neg2 b92) (neg2 b2)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b94 : ¬ v 94 := u4x0 (d2202 v h) (neg2 b63) (neg2 b15) (neg2 b88)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b25 : ¬ v 25 := u4x2 h.g0.c46 (neg2 b1) (neg2 b2) (neg2 b26)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  exact u3x3 h.g3.c453 (neg2 b76) (neg2 b81) b25

theorem d2204 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b75 : ¬ v 75 := u3x0 (d2114 v h) (neg2 b2) (neg2 b1)
  have b92 : v 92 := u3x0 (d2179 v h) (neg2 b2) (neg2 b1)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b86 : v 86 := u3x0 (d2196 v h) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b19 : ¬ v 19 := u4x2 h.g0.c31 (neg2 b1) (neg2 b2) (neg2 b20)
  have b88 : v 88 := u3x0 (d2199 v h) (neg2 b2) (neg2 b1)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b5 : v 5 := u3x0 (d2203 v h) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d1936 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : ¬ v 37 := u6x0 (d1937 v h) (neg2 b86) (neg2 b88) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c47 (neg2 b1) (neg2 b5) (neg2 b27)
  have b74 : ¬ v 74 := u3x0 h.g2.c437 (neg2 b57) b25
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b82 : ¬ v 82 := u3x1 h.g3.c454 (neg2 b76) b31
  have b83 : ¬ v 83 := u3x1 h.g3.c455 (neg2 b76) b37
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b133 : v 133 := u8x1 (d2012 v h) b19 b99 b116 (neg2 b56) b97 b114 b131
  have b84 : v 84 := u2x1 h.g6.c824 (neg2 b133)
  have b43 : v 43 := u3x2 h.g3.c456 (neg2 b76) (neg2 b84)
  have b44 : ¬ v 44 := u4x3 h.g0.c91 (neg2 b1) (neg2 b2) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g0.c92 (neg2 b1) (neg2 b5) (neg2 b43)
  have b64 : ¬ v 64 := u3x1 h.g3.c473 (neg2 b86) b44
  have b63 : ¬ v 63 := u3x1 h.g3.c490 (neg2 b88) b45
  exact u2x2 h.g2.c428 b63 b64

theorem d2205 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 15 ∨ ¬ v 14 ∨ v 134 ∨ v 117 ∨ v 100 ∨ ¬ v 85 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  exact u4x4 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20) (neg2 b21)

theorem d2206 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 85 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : ¬ v 38 := u4x2 h.g1.c246 (neg2 b14) (neg2 b15) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g1.c242 (neg2 b13) (neg2 b15) (neg2 b39)
  have b61 : ¬ v 61 := u3x1 h.g3.c464 (neg2 b85) b38
  have b62 : ¬ v 62 := u3x1 h.g2.c447 (neg2 b75) b37
  exact u2x2 h.g2.c427 b61 b62

theorem d2207 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 94 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 90 ∨ v 101 ∨ v 135 ∨ v 118 ∨ ¬ v 75 ∨ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b80 : ¬ v 80 := u8x0 (d2205 v h) (neg2 b15) (neg2 b14) b134 b117 b100 (neg2 b85) (neg2 b90)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b53 : ¬ v 53 := u4x2 (d2089 v h) (neg2 b91) (neg2 b94) (neg2 b51)
  have b59 : ¬ v 59 := u4x3 (d2162 v h) (neg2 b94) (neg2 b91) (neg2 b51)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b33 : ¬ v 33 := u4x3 h.g1.c227 (neg2 b13) (neg2 b15) (neg2 b31)
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b39 : ¬ v 39 := u6x0 (d2206 v h) (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b85) (neg2 b75)
  have b83 : ¬ v 83 := u3x1 h.g3.c505 (neg2 b90) b39
  have b119 : ¬ v 119 := u2x0 h.g5.c724 b83
  have b136 : v 136 := u8x2 (d1134 v h) b4 b119 b102 b118 b101 b135 (neg2 b51)
  have b84 : v 84 := u2x1 h.g6.c849 (neg2 b136)
  have b45 : v 45 := u3x2 h.g3.c506 (neg2 b90) (neg2 b84)
  have b44 : ¬ v 44 := u4x2 h.g1.c261 (neg2 b14) (neg2 b15) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c257 (neg2 b13) (neg2 b15) (neg2 b45)
  have b63 : ¬ v 63 := u3x1 h.g3.c465 (neg2 b85) b44
  have b64 : ¬ v 64 := u3x1 h.g3.c448 (neg2 b75) b43
  exact u2x2 h.g2.c428 b63 b64

theorem d2209 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 137 ∨ v 15 ∨ ¬ v 94 ∨ ¬ v 51 ∨ ¬ v 79 ∨ v 138 ∨ v 104 ∨ v 121 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b59 : ¬ v 59 := u4x3 (d2162 v h) (neg2 b94) (neg2 b91) (neg2 b51)
  have b21 : ¬ v 21 := u5x1 (d2029 v h) (neg2 b94) (neg2 b55) (neg2 b51) (neg2 b6)
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2210 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 94 ∨ ¬ v 14 ∨ v 134 ∨ v 117 ∨ v 100 ∨ ¬ v 85 ∨ ¬ v 90 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b55 : ¬ v 55 := u5x2 (d2029 v h) (neg2 b94) (neg2 b21) (neg2 b51) (neg2 b6)
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  exact u3x3 h.g2.c444 (neg2 b75) (neg2 b56) b19

theorem d2211 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 90 ∨ v 101 ∨ v 135 ∨ v 138 ∨ v 104 ∨ v 121 ∨ v 118 ∨ ¬ v 75 ∨ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b15 : ¬ v 15 := u10x0 (d2207 v h) (neg2 b94) (neg2 b85) b4 (neg2 b90) b101 b135 b118 (neg2 b75) b92
  have b6 : v 6 := u7x0 (d2077 v h) b15 (neg2 b79) b138 b104 b121 (neg2 b51)
  have b53 : ¬ v 53 := u6x1 (d1260 v h) b15 (neg2 b79) b121 b138 b104
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b80 : ¬ v 80 := u11x0 (d2210 v h) (neg2 b13) (neg2 b6) (neg2 b94) (neg2 b14) b134 b117 b100 (neg2 b85) (neg2 b90) (neg2 b75)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b137 : v 137 := u9x1 (d2209 v h) (neg2 b91) b15 (neg2 b94) (neg2 b51) (neg2 b79) b138 b104 b121
  have b27 : ¬ v 27 := u4x2 h.g1.c145 (neg2 b6) (neg2 b8) (neg2 b28)
  exact u3x3 h.g6.c863 (neg2 b137) (neg2 b57) b27

theorem d2212 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 91 ∨ ¬ v 15 ∨ v 94 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 90 ∨ ¬ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c458 (neg2 b85)
  have b14 : v 14 := u4x0 (d1929 v h) (neg2 b79) (neg2 b51) b4
  have b63 : ¬ v 63 := u5x0 (d1931 v h) (neg2 b16) (neg2 b91) (neg2 b85) (neg2 b14)
  have b57 : ¬ v 57 := u5x0 (d1972 v h) (neg2 b16) (neg2 b91) (neg2 b14) (neg2 b85)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b95 : ¬ v 95 := u4x1 (d2004 v h) (neg2 b64) (neg2 b75) (neg2 b1)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b26 : v 26 := u5x2 (d2003 v h) (neg2 b81) (neg2 b58) (neg2 b51) b4
  exact u4x4 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26) (neg2 b27)

end Cached8101.SixReverse
