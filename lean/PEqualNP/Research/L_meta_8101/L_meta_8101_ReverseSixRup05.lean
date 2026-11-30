import PEqualNP.Research.L_meta_8101.L_meta_8101_ReverseSixRup04

namespace Cached8101.SixReverse

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d2796 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 60 ∨ ¬ v 26 ∨ ¬ v 78 ∨ v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b57 : ¬ v 57 := u5x1 (d2021 v h) (neg2 b91) (neg2 b51) (neg2 b88) (neg2 b6)
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b32 : ¬ v 32 := u5x3 (d1288 v h) (neg2 b75) (neg2 b26) (neg2 b58) (neg2 b60)
  have b135 : ¬ v 135 := u3x0 h.g6.c847 (neg2 b60) b32
  have b118 : ¬ v 118 := u3x0 h.g5.c722 (neg2 b60) b32
  have b101 : v 101 := u6x4 (d2110 v h) b4 (neg2 b78) b118 (neg2 b51) b135
  have b64 : ¬ v 64 := u5x0 (d2795 v h) (neg2 b101) (neg2 b25) (neg2 b26) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g1.c190 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d2797 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 15 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 85 ∨ v 4 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  exact u8x8 (d1490 v h) (neg2 b26) (neg2 b2) (neg2 b20) (neg2 b80) (neg2 b88) b103 (neg2 b75) b15

theorem d2798 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 87 ∨ v 85 ∨ v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b2 : v 2 := u7x6 (d2254 v h) (neg2 b50) (neg2 b78) b134 b117 b100 b4
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b94 : ¬ v 94 := u6x0 (d2793 v h) b92 (neg2 b3) (neg2 b51) (neg2 b75) (neg2 b88)
  have b26 : v 26 := u5x1 (d2041 v h) (neg2 b87) b94 (neg2 b51) b4
  have b15 : ¬ v 15 := u11x0 (d2794 v h) (neg2 b26) b94 b92 (neg2 b3) b85 b4 (neg2 b6) (neg2 b51) (neg2 b75) (neg2 b53)
  have b80 : ¬ v 80 := u8x0 (d2797 v h) b15 (neg2 b26) (neg2 b2) b85 b4 (neg2 b75) (neg2 b88)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b60 : ¬ v 60 := u8x1 (d2796 v h) (neg2 b91) (neg2 b26) (neg2 b78) b4 (neg2 b51) (neg2 b75) (neg2 b88)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g1.c160 (neg2 b6) (neg2 b8) (neg2 b33) (neg2 b34)

theorem d2799 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 10 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b47 : v 47 := u3x2 h.g4.c540 (neg2 b94) (neg2 b63)
  exact u4x4 h.g1.c191 (neg2 b6) (neg2 b10) (neg2 b45) (neg2 b47)

theorem d2800 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 92 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b10 : v 10 := u3x2 h.g4.c535 (neg2 b94) (neg2 b51)
  have b63 : ¬ v 63 := u5x0 (d2799 v h) (neg2 b10) (neg2 b94) (neg2 b6) (neg2 b88)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b60 : ¬ v 60 := u4x1 (d2567 v h) (neg2 b64) (neg2 b75) (neg2 b92)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u4x4 h.g1.c161 (neg2 b6) (neg2 b10) (neg2 b33) (neg2 b35)

theorem d2801 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b85 : ¬ v 85 := u5x0 (d2792 v h) b4 (neg2 b51) (neg2 b75) b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b2 : v 2 := u7x6 (d2254 v h) (neg2 b50) (neg2 b78) b134 b117 b100 b4
  have b92 : v 92 := u7x0 (d2798 v h) (neg2 b87) b85 b4 (neg2 b51) (neg2 b75) (neg2 b88)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b20 : v 20 := u5x0 (d2257 v h) (neg2 b51) (neg2 b78) b4 (neg2 b56)
  have b95 : ¬ v 95 := u5x0 (d1525 v h) (neg2 b2) (neg2 b56) (neg2 b50) (neg2 b20)
  have b94 : ¬ v 94 := u5x0 (d2800 v h) (neg2 b92) (neg2 b51) (neg2 b75) (neg2 b88)
  have b26 : v 26 := u6x0 (d2042 v h) b94 (neg2 b92) (neg2 b51) b85 b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b58 : ¬ v 58 := u5x2 (d1594 v h) (neg2 b75) (neg2 b26) (neg2 b20) (neg2 b56)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b99 : ¬ v 99 := u3x0 h.g4.c579 (neg2 b81) b25
  have b116 : ¬ v 116 := u3x0 h.g5.c704 (neg2 b81) b25
  have b133 : ¬ v 133 := u3x0 h.g6.c829 (neg2 b81) b25
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  exact u7x7 (d2714 v h) (neg2 b50) b116 b114 b131 b99 b133 b97

theorem d2804 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 80 ∨ v 15 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b121 : ¬ v 121 := u3x1 (d2378 v h) b21 (neg2 b88)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  exact u7x7 (d1523 v h) (neg2 b80) b104 b138 b121 b21 b15 (neg2 b53)

theorem d2805 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 92 ∨ ¬ v 4 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b94 : ¬ v 94 := u5x2 (d2625 v h) (neg2 b53) (neg2 b85) (neg2 b51) (neg2 b4)
  have b57 : ¬ v 57 := u5x0 (d2423 v h) (neg2 b85) (neg2 b6) (neg2 b4) (neg2 b88)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b21 : v 21 := u4x0 (d2804 v h) (neg2 b80) b15 (neg2 b88)
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b55 : ¬ v 55 := u3x1 h.g3.c461 (neg2 b85) b20
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b23 : v 23 := u4x1 (d2662 v h) b55 b94 b92
  have b81 : ¬ v 81 := u7x0 (d2375 v h) b27 b121 b104 b138 b15 (neg2 b53)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b60 : ¬ v 60 := u5x0 (d2776 v h) (neg2 b95) (neg2 b23) (neg2 b19) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  exact u4x4 h.g1.c156 (neg2 b4) (neg2 b6) (neg2 b32) (neg2 b33)

theorem d2806 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 3 ∨ ¬ v 87 ∨ ¬ v 4 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  exact u4x4 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19) (neg2 b20)

theorem d2807 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 60 ∨ ¬ v 95 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u4x4 h.g2.c394 (neg2 b31) (neg2 b35) (neg2 b43) (neg2 b47)

theorem d2808 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 8 ∨ ¬ v 91 ∨ ¬ v 6 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g1.c190 (neg2 b6) (neg2 b8) (neg2 b45) (neg2 b46)

theorem d2809 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 51 ∨ ¬ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b4 : v 4 := u4x0 (d2801 v h) (neg2 b51) (neg2 b75) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b85 : ¬ v 85 := u6x0 (d2805 v h) b92 (neg2 b4) (neg2 b51) (neg2 b75) (neg2 b88)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b26 : ¬ v 26 := u6x0 (d2406 v h) (neg2 b6) (neg2 b3) (neg2 b75) (neg2 b4) (neg2 b88)
  have b94 : ¬ v 94 := u6x0 (d2793 v h) b92 (neg2 b3) (neg2 b51) (neg2 b75) (neg2 b88)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b80 : ¬ v 80 := u5x0 (d2806 v h) (neg2 b3) (neg2 b87) (neg2 b4) (neg2 b75)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b8 : v 8 := u3x2 h.g3.c510 (neg2 b91) (neg2 b51)
  have b63 : ¬ v 63 := u5x0 (d2808 v h) (neg2 b8) (neg2 b91) (neg2 b6) (neg2 b88)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b60 : ¬ v 60 := u4x1 (d2807 v h) (neg2 b64) (neg2 b95) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g1.c160 (neg2 b6) (neg2 b8) (neg2 b33) (neg2 b34)

theorem d2810 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 92 ∨ ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : ¬ v 57 := u5x0 (d2423 v h) (neg2 b85) (neg2 b6) (neg2 b4) (neg2 b88)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b60 : ¬ v 60 := u6x0 (d2790 v h) (neg2 b25) (neg2 b92) (neg2 b85) (neg2 b75) (neg2 b88)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b32 : v 32 := u3x2 h.g3.c463 (neg2 b85) (neg2 b59)
  exact u4x4 h.g1.c156 (neg2 b4) (neg2 b6) (neg2 b32) (neg2 b33)

theorem d2811 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b4 : v 4 := u4x0 (d2801 v h) (neg2 b51) (neg2 b75) b86
  have b92 : v 92 := u4x0 (d2809 v h) (neg2 b51) (neg2 b75) b86
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b94 : ¬ v 94 := u5x0 (d2800 v h) (neg2 b92) (neg2 b51) (neg2 b75) (neg2 b88)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b85 : ¬ v 85 := u6x0 (d2810 v h) (neg2 b92) (neg2 b4) (neg2 b6) (neg2 b75) (neg2 b88)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u4x0 (d2442 v h) (neg2 b78) (neg2 b51) (neg2 b50)
  have b26 : ¬ v 26 := u6x0 (d2406 v h) (neg2 b6) (neg2 b3) (neg2 b75) (neg2 b4) (neg2 b88)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b60 : ¬ v 60 := u5x0 (d2776 v h) (neg2 b95) (neg2 b23) (neg2 b19) (neg2 b75)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b37 : ¬ v 37 := u5x3 (d1711 v h) (neg2 b88) (neg2 b3) (neg2 b51) (neg2 b61)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b38 : ¬ v 38 := u4x2 h.g1.c171 (neg2 b4) (neg2 b6) (neg2 b39)
  have b97 : ¬ v 97 := u3x0 h.g4.c564 (neg2 b61) b37
  have b131 : ¬ v 131 := u3x0 h.g6.c815 (neg2 b61) b37
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b83 : ¬ v 83 := u3x1 h.g3.c480 (neg2 b87) b38
  have b32 : ¬ v 32 := u4x2 h.g1.c156 (neg2 b4) (neg2 b6) (neg2 b33)
  have b31 : ¬ v 31 := u4x2 h.g1.c152 (neg2 b3) (neg2 b6) (neg2 b33)
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b82 : ¬ v 82 := u3x1 h.g3.c479 (neg2 b87) b32
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b133 : v 133 := u7x5 (d2714 v h) (neg2 b50) b116 b114 b131 b99 b97
  have b84 : v 84 := u2x1 h.g6.c824 (neg2 b133)
  have b44 : v 44 := u3x2 h.g3.c481 (neg2 b87) (neg2 b84)
  have b43 : ¬ v 43 := u4x2 h.g1.c181 (neg2 b3) (neg2 b4) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c186 (neg2 b4) (neg2 b6) (neg2 b44)
  have b64 : ¬ v 64 := u3x1 h.g3.c448 (neg2 b75) b43
  have b63 : ¬ v 63 := u3x1 h.g3.c490 (neg2 b88) b45
  exact u2x2 h.g2.c428 b63 b64

theorem d2812 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 94 ∨ v 102 ∨ v 119 ∨ v 136 ∨ v 4 ∨ ¬ v 52 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b63 : ¬ v 63 := u4x1 (d2202 v h) (neg2 b94) (neg2 b15) (neg2 b88)
  have b14 : ¬ v 14 := u9x2 (d2357 v h) (neg2 b57) (neg2 b15) b101 b135 b118 b4 b86 (neg2 b88)
  have b134 : ¬ v 134 := u2x0 h.g6.c833 b63
  exact u8x8 (d1501 v h) b14 b119 b102 b136 b4 (neg2 b53) (neg2 b52) b134

theorem d2813 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 102 ∨ v 119 ∨ v 136 ∨ v 4 ∨ ¬ v 52 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b134 : ¬ v 134 := u3x0 h.g6.c836 (neg2 b53) b14
  exact u8x8 (d1501 v h) b14 b119 b102 b136 b4 (neg2 b53) (neg2 b52) b134

theorem d2814 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 4 ∨ v 92 ∨ ¬ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b51 : ¬ v 51 := u3x0 (d2811 v h) (neg2 b75) b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b14 : v 14 := u7x0 (d2813 v h) b102 b119 b136 b4 (neg2 b52) (neg2 b53)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b26 : v 26 := u5x1 (d2182 v h) b4 (neg2 b57) (neg2 b52) b86
  have b15 : ¬ v 15 := u8x0 (d2812 v h) (neg2 b94) b102 b119 b136 b4 (neg2 b52) b86
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b91 : ¬ v 91 := u5x0 (d2364 v h) (neg2 b26) (neg2 b57) (neg2 b14) (neg2 b53)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b21 : v 21 := u4x0 (d2804 v h) (neg2 b80) b15 (neg2 b88)
  exact u4x4 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19) (neg2 b21)

theorem d2815 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 94 ∨ v 4 ∨ v 92 ∨ ¬ v 78 ∨ v 85 ∨ ¬ v 52 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b14 : v 14 := u7x0 (d2813 v h) b102 b119 b136 b4 (neg2 b52) (neg2 b53)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b122 : ¬ v 122 := u3x0 h.g6.c751 (neg2 b78) b6
  have b139 : ¬ v 139 := u3x0 h.g6.c876 (neg2 b78) b6
  have b105 : ¬ v 105 := u3x0 h.g5.c626 (neg2 b78) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b15 : v 15 := u8x0 (d1277 v h) (neg2 b53) b122 b105 b121 b104 b139 b138
  have b91 : ¬ v 91 := u8x1 (d2405 v h) b6 b138 b104 b121 b89 (neg2 b78) (neg2 b88)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b23 : ¬ v 23 := u4x3 h.g0.c124 (neg2 b3) (neg2 b10) (neg2 b19)
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b55 : v 55 := u4x0 (d2662 v h) b23 b94 b92
  exact u3x3 h.g3.c486 (neg2 b88) (neg2 b55) b21

theorem d2816 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 95 ∨ ¬ v 10 ∨ ¬ v 52 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u5x3 (d1091 v h) (neg2 b75) (neg2 b60) (neg2 b52) (neg2 b10)
  exact u3x3 h.g4.c546 (neg2 b95) (neg2 b60) b35

theorem d2817 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 95 ∨ ¬ v 10 ∨ ¬ v 52 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u5x5 (d964 v h) (neg2 b75) (neg2 b10) (neg2 b52) (neg2 b47) (neg2 b64)

theorem d2818 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 6 ∨ v 94 ∨ v 4 ∨ ¬ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : ¬ v 51 := u3x0 (d2811 v h) (neg2 b75) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b14 : v 14 := u7x0 (d2813 v h) b102 b119 b136 b4 (neg2 b52) (neg2 b53)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b15 : ¬ v 15 := u9x2 (d2359 v h) (neg2 b91) (neg2 b78) (neg2 b14) b101 b135 b118 b4 (neg2 b88)
  have b57 : ¬ v 57 := u7x0 (d2524 v h) (neg2 b53) (neg2 b91) (neg2 b14) (neg2 b52) b4 b86
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b20 : v 20 := u7x0 (d2478 v h) (neg2 b55) (neg2 b78) b101 b135 b118 b4
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b27 : ¬ v 27 := u4x3 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b25)
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b81 : ¬ v 81 := u7x0 (d2375 v h) b27 b121 b104 b138 b15 (neg2 b53)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b60 : ¬ v 60 := u5x0 (d2816 v h) (neg2 b95) (neg2 b10) (neg2 b52) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b32 : ¬ v 32 := u5x2 (d1975 v h) (neg2 b91) (neg2 b59) (neg2 b53) (neg2 b14)
  have b134 : ¬ v 134 := u3x0 h.g6.c839 (neg2 b59) b32
  have b117 : ¬ v 117 := u3x0 h.g5.c714 (neg2 b59) b32
  have b100 : v 100 := u8x7 (d1805 v h) (neg2 b78) b135 b101 b118 b4 b134 b117
  have b64 : ¬ v 64 := u5x0 (d2817 v h) (neg2 b95) (neg2 b10) (neg2 b52) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b44 : v 44 := u3x2 h.g4.c590 (neg2 b100) (neg2 b63)
  exact u4x4 h.g2.c321 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d2819 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 92 ∨ ¬ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b51 : ¬ v 51 := u3x0 (d2811 v h) (neg2 b75) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b94 : ¬ v 94 := u5x0 (d2814 v h) b4 b92 (neg2 b75) b86
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b6 : v 6 := u9x0 (d2815 v h) b94 b4 b92 (neg2 b78) b85 (neg2 b52) (neg2 b75) (neg2 b88)
  have b91 : ¬ v 91 := u6x0 (d2818 v h) (neg2 b6) b94 b4 (neg2 b75) b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b21 : ¬ v 21 := u4x3 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b19)
  have b23 : ¬ v 23 := u4x3 h.g0.c124 (neg2 b3) (neg2 b10) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  exact u4x4 (d2662 v h) b55 b23 b94 b92

theorem d2820 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 91 ∨ ¬ v 4 ∨ ¬ v 87 ∨ ¬ v 52 ∨ ¬ v 75 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b61 : ¬ v 61 := u4x3 (d1402 v h) (neg2 b94) (neg2 b91) (neg2 b53)
  have b15 : ¬ v 15 := u5x3 (d2148 v h) (neg2 b94) (neg2 b21) (neg2 b55) (neg2 b53)
  have b63 : ¬ v 63 := u4x0 (d1399 v h) (neg2 b57) (neg2 b88) (neg2 b91)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b120 : ¬ v 120 := u2x0 h.g5.c733 b61
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b44 : ¬ v 44 := u5x2 (d1759 v h) (neg2 b75) (neg2 b4) (neg2 b64) (neg2 b52)
  have b38 : ¬ v 38 := u4x3 h.g1.c166 (neg2 b3) (neg2 b4) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g1.c167 (neg2 b3) (neg2 b6) (neg2 b37)
  have b26 : ¬ v 26 := u6x0 (d2406 v h) (neg2 b6) (neg2 b3) (neg2 b75) (neg2 b4) (neg2 b88)
  have b45 : ¬ v 45 := u4x3 h.g1.c182 (neg2 b3) (neg2 b6) (neg2 b43)
  have b101 : ¬ v 101 := u3x0 h.g4.c598 (neg2 b64) b44
  have b118 : ¬ v 118 := u3x0 h.g5.c723 (neg2 b64) b44
  have b135 : ¬ v 135 := u3x0 h.g6.c848 (neg2 b62) b38
  have b104 : ¬ v 104 := u3x0 h.g5.c622 (neg2 b62) b39
  have b138 : ¬ v 138 := u3x0 h.g6.c873 (neg2 b62) b39
  have b121 : ¬ v 121 := u3x0 h.g6.c748 (neg2 b64) b45
  exact u14x14 (d2390 v h) (neg2 b57) b26 (neg2 b91) (neg2 b52) (neg2 b87) b138 b104 b121 b101 b135 b118 (neg2 b75) (neg2 b4) (neg2 b88)

theorem d2821 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 91 ∨ ¬ v 78 ∨ ¬ v 52 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  exact u8x8 (d2405 v h) b6 (neg2 b91) b138 b104 b121 b89 (neg2 b78) (neg2 b88)

theorem d2822 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b51 : ¬ v 51 := u3x0 (d2811 v h) (neg2 b75) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b4 : v 4 := u4x0 (d2819 v h) b92 (neg2 b75) b86
  have b80 : ¬ v 80 := u5x0 (d2806 v h) (neg2 b3) (neg2 b87) (neg2 b4) (neg2 b75)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : v 91 := u3x0 h.g3.c507 b92 b93
  have b94 : ¬ v 94 := u7x0 (d2820 v h) (neg2 b91) (neg2 b4) (neg2 b87) (neg2 b52) (neg2 b75) (neg2 b88)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b6 : v 6 := u5x0 (d2821 v h) (neg2 b91) (neg2 b78) (neg2 b52) (neg2 b88)
  have b26 : ¬ v 26 := u6x0 (d2406 v h) (neg2 b6) (neg2 b3) (neg2 b75) (neg2 b4) (neg2 b88)
  have b81 : ¬ v 81 := u3x1 h.g3.c478 (neg2 b87) b26
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b60 : ¬ v 60 := u5x0 (d2816 v h) (neg2 b95) (neg2 b10) (neg2 b52) (neg2 b75)
  have b64 : ¬ v 64 := u5x0 (d2817 v h) (neg2 b95) (neg2 b10) (neg2 b52) (neg2 b75)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  exact u4x4 h.g2.c400 (neg2 b33) (neg2 b34) (neg2 b45) (neg2 b46)

theorem d2823 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 92 ∨ ¬ v 52 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u5x5 (d1498 v h) (neg2 b75) (neg2 b8) (neg2 b46) (neg2 b52) (neg2 b64)

theorem d2824 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 92 ∨ ¬ v 52 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  exact u5x5 (d1630 v h) (neg2 b75) (neg2 b28) (neg2 b8) (neg2 b52) (neg2 b58)

theorem d2825 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 134 ∨ v 117 ∨ v 100 ∨ v 118 ∨ ¬ v 78 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inl z))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  exact u8x8 (d1805 v h) (neg2 b78) b135 b101 b118 b4 b134 b117 b100

theorem d2826 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr z)
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b51 : ¬ v 51 := u3x0 (d2811 v h) (neg2 b75) b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b92 : v 92 := u3x0 (d2822 v h) (neg2 b75) b86
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b62 : ¬ v 62 := u4x1 (d1524 v h) (neg2 b52) (neg2 b92) (neg2 b75)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b118 : ¬ v 118 := u2x0 h.g5.c716 b62
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b64 : ¬ v 64 := u4x0 (d2823 v h) (neg2 b92) (neg2 b52) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b45 : v 45 := u3x2 h.g3.c490 (neg2 b88) (neg2 b63)
  have b94 : ¬ v 94 := u4x1 (d1812 v h) (neg2 b88) (neg2 b61) (neg2 b63)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b9 : ¬ v 9 := u4x1 h.g0.c13 (neg2 b7) (neg2 b8) (neg2 b10)
  have b95 : ¬ v 95 := u3x0 h.g4.c542 (neg2 b50) b9
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b26 : v 26 := u3x2 h.g3.c478 (neg2 b87) (neg2 b81)
  have b58 : ¬ v 58 := u4x0 (d2824 v h) (neg2 b92) (neg2 b52) (neg2 b75)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b44 : ¬ v 44 := u4x2 h.g2.c366 (neg2 b26) (neg2 b27) (neg2 b45)
  have b38 : ¬ v 38 := u4x2 h.g2.c351 (neg2 b26) (neg2 b27) (neg2 b39)
  have b100 : ¬ v 100 := u3x0 h.g4.c590 (neg2 b63) b44
  have b117 : ¬ v 117 := u3x0 h.g5.c715 (neg2 b63) b44
  have b134 : ¬ v 134 := u3x0 h.g6.c840 (neg2 b61) b38
  have b4 : v 4 := u7x0 (d2825 v h) b134 b117 b100 b118 (neg2 b78) (neg2 b52)
  have b25 : ¬ v 25 := u4x2 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b26)
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  exact u5x5 (d2573 v h) b25 b131 b114 b94 (neg2 b75)

theorem d2828 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b61 : ¬ v 61 := u4x0 (d1971 v h) (neg2 b91) (neg2 b53) (neg2 b85)
  have b15 : ¬ v 15 := u5x2 (d2015 v h) (neg2 b91) (neg2 b51) (neg2 b53) (neg2 b6)
  have b5 : ¬ v 5 := u5x1 (d977 v h) (neg2 b55) (neg2 b88) (neg2 b2) (neg2 b85)
  have b120 : ¬ v 120 := u2x0 h.g5.c733 b61
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  exact u6x6 (d1616 v h) b5 b75 b137 b103 b120 (neg2 b88)

theorem d2829 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 20 ∨ ¬ v 80 ∨ ¬ v 14 ∨ ¬ v 2 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b74 : ¬ v 74 := u2x0 h.g2.c433 b49
  have b76 : ¬ v 76 := u7x0 (d1516 v h) (neg2 b20) (neg2 b2) (neg2 b80) (neg2 b50) (neg2 b14) (neg2 b53)
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d2830 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 4 ∨ v 92 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b91 : ¬ v 91 := u5x0 (d2828 v h) (neg2 b2) (neg2 b85) (neg2 b51) b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u6x0 (d2002 v h) (neg2 b80) b100 b134 b117 (neg2 b85)
  have b49 : v 49 := u6x0 (d2829 v h) (neg2 b20) (neg2 b80) (neg2 b14) (neg2 b2) b86
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  exact u4x4 (d2804 v h) b21 (neg2 b80) b15 (neg2 b88)

theorem d2831 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 78 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b74 : ¬ v 74 := u4x3 (d1011 v h) (neg2 b51) (neg2 b53) (neg2 b91)
  have b15 : ¬ v 15 := u5x2 (d2015 v h) (neg2 b91) (neg2 b51) (neg2 b53) (neg2 b6)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b19 : ¬ v 19 := u4x2 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b21)
  have b49 : ¬ v 49 := u5x1 (d1553 v h) (neg2 b91) (neg2 b5) (neg2 b51) (neg2 b6)
  have b50 : ¬ v 50 := u4x1 (d2534 v h) b19 (neg2 b55) b75
  exact u2x2 h.g2.c421 b49 b50

theorem d2832 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 8 ∨ ¬ v 93 ∨ ¬ v 6 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  have b50 : ¬ v 50 := u5x0 (d2713 v h) (neg2 b77) b131 b114 b97
  have b5 : ¬ v 5 := u4x0 h.g0.c10 (neg2 b7) (neg2 b6) (neg2 b8)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  exact u3x3 h.g3.c484 (neg2 b88) (neg2 b49) b5

theorem d2833 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 78 ∨ ¬ v 51 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : ¬ v 74 := u3x0 h.g2.c434 (neg2 b51) b3
  have b76 : ¬ v 76 := u3x0 h.g3.c450 (neg2 b78) b3
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d2834 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 92 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b85 : ¬ v 85 := u5x0 (d2830 v h) b4 b92 (neg2 b51) b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b91 : ¬ v 91 := u4x0 (d2831 v h) (neg2 b78) (neg2 b51) b86
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b8 : v 8 := u3x2 h.g3.c526 (neg2 b93) (neg2 b78)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b13 : v 13 := u5x0 (d2832 v h) (neg2 b8) (neg2 b93) (neg2 b6) b86
  have b3 : v 3 := u4x0 (d2833 v h) (neg2 b78) (neg2 b51) b75
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b21 : v 21 := u4x0 (d2804 v h) (neg2 b80) b15 (neg2 b88)
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b19 : ¬ v 19 := u4x2 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b21)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b20) (neg2 b21)
  have b74 : v 74 := u5x1 (d2372 v h) b75 b4 b86 b2
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  exact u5x5 (d2467 v h) b19 (neg2 b80) b131 b114 b97

theorem d2835 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 92 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b4 : v 4 := u4x0 (d2834 v h) b92 (neg2 b51) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b19 : v 19 := u6x0 (d2661 v h) b92 (neg2 b4) (neg2 b85) (neg2 b51) b75
  have b74 : ¬ v 74 := u5x0 (d1687 v h) (neg2 b14) (neg2 b4) (neg2 b53) (neg2 b51)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b91 : ¬ v 91 := u5x0 (d2082 v h) (neg2 b53) (neg2 b14) (neg2 b4) (neg2 b51)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b2 : ¬ v 2 := u4x0 h.g0.c6 (neg2 b5) (neg2 b4) (neg2 b6)
  have b21 : v 21 := u4x0 (d2804 v h) (neg2 b80) b15 (neg2 b88)
  have b49 : ¬ v 49 := u3x1 h.g3.c459 (neg2 b85) b2
  have b3 : ¬ v 3 := u4x0 h.g0.c122 (neg2 b6) (neg2 b19) (neg2 b21)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b131 : ¬ v 131 := u3x0 h.g6.c810 (neg2 b51) b3
  have b97 : ¬ v 97 := u3x0 h.g4.c560 (neg2 b51) b3
  have b114 : ¬ v 114 := u3x0 h.g5.c685 (neg2 b51) b3
  exact u5x5 (d2713 v h) (neg2 b50) (neg2 b77) b131 b114 b97

theorem d2836 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b4 : v 4 := u4x0 (d2834 v h) b92 (neg2 b51) b86
  have b85 : ¬ v 85 := u4x0 (d2835 v h) b92 (neg2 b51) b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b80 : ¬ v 80 := u5x0 (d2748 v h) (neg2 b87) (neg2 b51) b75 (neg2 b4)
  have b91 : ¬ v 91 := u4x0 (d2831 v h) (neg2 b78) (neg2 b51) b86
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d2837 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 2 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 92 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b63 : ¬ v 63 := u4x0 (d2788 v h) (neg2 b15) (neg2 b85) (neg2 b88)
  have b5 : ¬ v 5 := u4x1 h.g0.c21 (neg2 b2) (neg2 b14) (neg2 b15)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b26 : ¬ v 26 := u7x0 (d2046 v h) (neg2 b14) (neg2 b15) (neg2 b7) (neg2 b88) (neg2 b92) (neg2 b2)
  have b95 : v 95 := u4x1 (d2458 v h) b26 (neg2 b85) b4
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  exact u5x5 (d978 v h) (neg2 b92) (neg2 b9) (neg2 b50) (neg2 b47) (neg2 b64)

theorem d2838 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 92 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u5x0 (d2194 v h) (neg2 b85) (neg2 b5) (neg2 b88) (neg2 b2)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b39 : ¬ v 39 := u6x0 (d2586 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b85) (neg2 b92)
  have b26 : ¬ v 26 := u4x2 h.g0.c52 (neg2 b2) (neg2 b7) (neg2 b28)
  have b61 : ¬ v 61 := u3x1 h.g3.c489 (neg2 b88) b39
  have b95 : v 95 := u4x1 (d2458 v h) b26 (neg2 b85) b4
  have b62 : v 62 := u2x1 h.g2.c427 b61
  exact u3x3 (d2258 v h) (neg2 b62) (neg2 b95) (neg2 b92)

theorem d2839 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 4 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : v 92 := u3x0 (d2836 v h) (neg2 b51) b86
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : v 2 := u4x3 (d2279 v h) (neg2 b85) b75 b4
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b90 : ¬ v 90 := u7x0 (d2594 v h) (neg2 b85) (neg2 b51) b75 (neg2 b92) b4 b86
  have b15 : ¬ v 15 := u6x0 (d2837 v h) (neg2 b2) (neg2 b85) b4 (neg2 b92) (neg2 b88)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b57 : ¬ v 57 := u5x0 (d2194 v h) (neg2 b85) (neg2 b5) (neg2 b88) (neg2 b2)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b7 : ¬ v 7 := u7x0 (d2838 v h) (neg2 b5) (neg2 b2) (neg2 b85) b4 (neg2 b92) (neg2 b88)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b63 : ¬ v 63 := u4x2 (d1696 v h) (neg2 b88) (neg2 b85) (neg2 b49)
  have b59 : ¬ v 59 := u4x2 (d1042 v h) (neg2 b85) (neg2 b88) (neg2 b49)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b34 : v 34 := u3x2 h.g3.c521 (neg2 b92) (neg2 b60)
  have b95 : ¬ v 95 := u5x0 (d1723 v h) (neg2 b34) (neg2 b60) (neg2 b46) (neg2 b64)
  have b26 : v 26 := u4x0 (d2458 v h) b95 (neg2 b85) b4
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : ¬ v 81 := u7x5 (d1469 v h) (neg2 b5) (neg2 b2) b90 (neg2 b58) (neg2 b26) (neg2 b14)
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2840 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 4 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : v 92 := u3x0 (d2836 v h) (neg2 b51) b86
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b85 : ¬ v 85 := u4x0 (d2839 v h) b4 (neg2 b51) b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b20 : v 20 := u5x0 (d2257 v h) (neg2 b51) (neg2 b78) b4 (neg2 b56)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b3 : v 3 := u4x0 (d2833 v h) (neg2 b78) (neg2 b51) b75
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b94 : ¬ v 94 := u5x0 (d2047 v h) (neg2 b15) (neg2 b53) (neg2 b51) (neg2 b6)
  have b13 : ¬ v 13 := u4x2 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b15)
  have b26 : v 26 := u6x0 (d2042 v h) b94 (neg2 b92) (neg2 b51) b85 b4
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b2 : v 2 := u5x4 (d2372 v h) b75 b74 b4 b86
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b99 : ¬ v 99 := u2x0 (d2689 v h) (neg2 b77)
  have b116 : ¬ v 116 := u2x0 (d2690 v h) (neg2 b77)
  have b133 : ¬ v 133 := u2x0 (d2695 v h) (neg2 b77)
  have b50 : ¬ v 50 := u5x0 (d2713 v h) (neg2 b77) b131 b114 b97
  have b19 : v 19 := u8x0 (d2012 v h) b133 b99 b116 (neg2 b56) b97 b114 b131
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  exact u5x5 (d2683 v h) b132 b115 (neg2 b77) (neg2 b49) b98

theorem d2841 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 4 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : ¬ v 15 := u4x0 (d2840 v h) b4 (neg2 b51) b86
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b85 : ¬ v 85 := u4x0 (d2839 v h) b4 (neg2 b51) b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u4x0 (d2833 v h) (neg2 b78) (neg2 b51) b75
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b49 : ¬ v 49 := u5x3 (d2593 v h) (neg2 b94) (neg2 b6) (neg2 b5) (neg2 b51)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b25 : ¬ v 25 := u4x2 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b27)
  have b98 : ¬ v 98 := u2x0 (d2686 v h) (neg2 b50)
  have b115 : ¬ v 115 := u2x0 (d2687 v h) (neg2 b50)
  have b132 : ¬ v 132 := u2x0 (d2688 v h) (neg2 b50)
  exact u6x6 (d2669 v h) b25 b115 b132 b98 (neg2 b57) b75

theorem d2842 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 26 ∨ v 94 ∨ ¬ v 5 ∨ v 15 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 134 ∨ v 117 ∨ v 100 ∨ v 4 ∨ ¬ v 56 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b2 : v 2 := u7x6 (d2254 v h) (neg2 b50) (neg2 b78) b134 b117 b100 b4
  have b95 : ¬ v 95 := u5x0 (d1525 v h) (neg2 b2) (neg2 b56) (neg2 b50) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b121 : ¬ v 121 := u3x1 (d2378 v h) b21 (neg2 b88)
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b81 : ¬ v 81 := u7x0 (d2375 v h) b27 b121 b104 b138 b15 (neg2 b53)
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d2843 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 4 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b92 : v 92 := u3x0 (d2836 v h) (neg2 b51) b86
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b85 : ¬ v 85 := u4x0 (d2839 v h) b4 (neg2 b51) b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b20 : v 20 := u5x0 (d2257 v h) (neg2 b51) (neg2 b78) b4 (neg2 b56)
  have b15 : ¬ v 15 := u4x0 (d2840 v h) b4 (neg2 b51) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b94 : ¬ v 94 := u4x0 (d2841 v h) b4 (neg2 b51) b86
  have b26 : v 26 := u6x0 (d2042 v h) b94 (neg2 b92) (neg2 b51) b85 b4
  have b50 : ¬ v 50 := u13x0 (d2842 v h) (neg2 b26) b94 (neg2 b5) b15 (neg2 b20) (neg2 b78) b134 b117 b100 b4 (neg2 b56) (neg2 b88)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b3 : v 3 := u4x0 (d2833 v h) (neg2 b78) (neg2 b51) b75
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b121 : ¬ v 121 := u3x1 (d2378 v h) b21 (neg2 b88)
  have b104 : ¬ v 104 := u3x0 h.g5.c620 (neg2 b56) b21
  have b138 : ¬ v 138 := u3x0 h.g6.c870 (neg2 b56) b21
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b81 : ¬ v 81 := u7x0 (d2375 v h) b27 b121 b104 b138 b15 (neg2 b53)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b115 : ¬ v 115 := u2x0 h.g5.c691 b62
  have b37 : ¬ v 37 := u5x3 (d1711 v h) (neg2 b88) (neg2 b3) (neg2 b51) (neg2 b61)
  have b38 : ¬ v 38 := u5x3 (d1437 v h) (neg2 b88) (neg2 b2) (neg2 b49) (neg2 b61)
  have b74 : ¬ v 74 := u3x0 h.g2.c439 (neg2 b61) b37
  have b83 : ¬ v 83 := u3x1 h.g3.c480 (neg2 b87) b38
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b116 : ¬ v 116 := u2x0 h.g5.c699 b83
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b99 : ¬ v 99 := u2x0 (d2689 v h) (neg2 b77)
  have b133 : ¬ v 133 := u2x0 (d2695 v h) (neg2 b77)
  have b19 : v 19 := u8x0 (d2012 v h) b133 b99 b116 (neg2 b56) b97 b114 b131
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  exact u5x5 (d2683 v h) b132 b115 (neg2 b77) (neg2 b49) b98

theorem d2844 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 74 ∨ ¬ v 26 ∨ v 15 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 134 ∨ v 117 ∨ v 100 ∨ v 4 ∨ ¬ v 92 ∨ ¬ v 6 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b25 : v 25 := u3x2 (d2542 v h) (neg2 b81) (neg2 b74)
  have b27 : ¬ v 27 := u4x3 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b25)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b104 : ¬ v 104 := u9x0 (d2256 v h) (neg2 b58) (neg2 b26) (neg2 b78) b134 b117 b100 b4 (neg2 b92)
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  exact u7x7 (d2375 v h) (neg2 b81) b27 b121 b104 b138 b15 (neg2 b53)

theorem d2845 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : v 92 := u3x0 (d2836 v h) (neg2 b51) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b100 : ¬ v 100 := u3x0 h.g4.c585 (neg2 b51) b4
  have b117 : ¬ v 117 := u3x0 h.g5.c710 (neg2 b51) b4
  have b134 : ¬ v 134 := u3x0 h.g6.c835 (neg2 b51) b4
  have b85 : ¬ v 85 := u4x0 (d2839 v h) b4 (neg2 b51) b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u4x0 (d2833 v h) (neg2 b78) (neg2 b51) b75
  have b15 : ¬ v 15 := u4x0 (d2840 v h) b4 (neg2 b51) b86
  have b94 : ¬ v 94 := u4x0 (d2841 v h) b4 (neg2 b51) b86
  have b26 : v 26 := u6x0 (d2042 v h) b94 (neg2 b92) (neg2 b51) b85 b4
  have b2 : ¬ v 2 := u4x0 (d2843 v h) b4 (neg2 b51) b86
  have b74 : v 74 := u5x1 (d2372 v h) b75 b4 b86 b2
  have b81 : ¬ v 81 := u13x0 (d2844 v h) (neg2 b74) (neg2 b26) b15 (neg2 b3) (neg2 b78) b134 b117 b100 b4 (neg2 b92) (neg2 b6) (neg2 b88)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b37 : ¬ v 37 := u5x3 (d1711 v h) (neg2 b88) (neg2 b3) (neg2 b51) (neg2 b61)
  exact u3x3 h.g2.c439 (neg2 b74) (neg2 b61) b37

theorem d2846 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b4 : v 4 := u3x0 (d2845 v h) (neg2 b51) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b14 : v 14 := u3x2 h.g3.c460 (neg2 b85) (neg2 b53)
  have b74 : ¬ v 74 := u5x0 (d1687 v h) (neg2 b14) (neg2 b4) (neg2 b53) (neg2 b51)
  have b15 : ¬ v 15 := u4x3 h.g0.c111 (neg2 b4) (neg2 b6) (neg2 b14)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b2 : ¬ v 2 := u4x0 h.g0.c6 (neg2 b5) (neg2 b4) (neg2 b6)
  have b49 : ¬ v 49 := u3x1 h.g3.c459 (neg2 b85) b2
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b98 : ¬ v 98 := u2x0 (d2686 v h) (neg2 b50)
  have b115 : ¬ v 115 := u2x0 (d2687 v h) (neg2 b50)
  have b132 : ¬ v 132 := u2x0 (d2688 v h) (neg2 b50)
  have b3 : v 3 := u6x2 (d2705 v h) b132 b115 (neg2 b77) (neg2 b51) b98
  have b13 : ¬ v 13 := u4x2 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b14)
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  exact u7x7 (d2707 v h) (neg2 b53) b13 b132 b97 (neg2 b77) b98 b115

theorem d2847 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b85 : ¬ v 85 := u3x0 (d2846 v h) (neg2 b51) b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b4 : v 4 := u3x0 (d2845 v h) (neg2 b51) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b74 : ¬ v 74 := u3x0 h.g2.c435 (neg2 b53) b13
  have b131 : ¬ v 131 := u3x0 h.g6.c811 (neg2 b53) b13
  have b114 : ¬ v 114 := u3x0 h.g5.c686 (neg2 b53) b13
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u3x2 h.g3.c475 (neg2 b87) (neg2 b77)
  have b50 : ¬ v 50 := u5x0 (d2713 v h) (neg2 b77) b131 b114 b97
  have b5 : ¬ v 5 := u4x1 h.g0.c6 (neg2 b2) (neg2 b4) (neg2 b6)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  exact u3x3 h.g3.c484 (neg2 b88) (neg2 b49) b5

theorem d2848 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr z)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b6 : v 6 := u3x2 h.g3.c485 (neg2 b88) (neg2 b51)
  have b92 : v 92 := u3x0 (d2836 v h) (neg2 b51) b86
  have b4 : v 4 := u3x0 (d2845 v h) (neg2 b51) b86
  have b85 : ¬ v 85 := u3x0 (d2846 v h) (neg2 b51) b86
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b3 : v 3 := u4x0 (d2833 v h) (neg2 b78) (neg2 b51) b75
  have b13 : v 13 := u3x0 (d2847 v h) (neg2 b51) b86
  have b94 : ¬ v 94 := u5x0 (d2581 v h) (neg2 b3) (neg2 b13) (neg2 b53) (neg2 b51)
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b2 : ¬ v 2 := u4x0 h.g0.c6 (neg2 b5) (neg2 b4) (neg2 b6)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b81 : ¬ v 81 := u5x0 (d2756 v h) (neg2 b3) (neg2 b74) (neg2 b87) (neg2 b4)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u3x0 (d2258 v h) (neg2 b95) (neg2 b92)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b37 : ¬ v 37 := u5x3 (d1711 v h) (neg2 b88) (neg2 b3) (neg2 b51) (neg2 b61)
  exact u3x3 h.g2.c439 (neg2 b74) (neg2 b61) b37

theorem d2849 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 56 ∨ ¬ v 80 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b76 : ¬ v 76 := u3x0 h.g3.c452 (neg2 b80) b19
  have b98 : ¬ v 98 := u3x0 h.g4.c570 (neg2 b56) b19
  have b132 : ¬ v 132 := u3x0 h.g6.c820 (neg2 b56) b19
  have b115 : ¬ v 115 := u3x0 h.g5.c695 (neg2 b56) b19
  have b99 : ¬ v 99 := u3x0 h.g4.c578 (neg2 b80) b19
  have b116 : ¬ v 116 := u3x0 h.g5.c703 (neg2 b80) b19
  have b133 : ¬ v 133 := u3x0 h.g6.c828 (neg2 b80) b19
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : ¬ v 49 := u7x4 (d2717 v h) b132 b115 b133 b116 b98 b99
  exact u2x2 h.g2.c433 (neg2 b74) b49

theorem d2850 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b14 : v 14 := u7x0 (d2813 v h) b102 b119 b136 b4 (neg2 b52) (neg2 b53)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b94 : ¬ v 94 := u8x1 (d2812 v h) (neg2 b15) b102 b119 b136 b4 (neg2 b52) b86
  have b91 : ¬ v 91 := u9x0 (d2359 v h) (neg2 b78) (neg2 b15) (neg2 b14) b101 b135 b118 b4 (neg2 b88)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b21 : ¬ v 21 := u4x3 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20)
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b23 : v 23 := u4x1 (d2662 v h) b55 b94 b92
  have b19 : v 19 := u4x0 (d2849 v h) (neg2 b56) (neg2 b80) b75
  have b74 : ¬ v 74 := u9x3 (d2482 v h) (neg2 b53) (neg2 b20) (neg2 b19) b102 b119 b136 (neg2 b52) b4
  have b3 : ¬ v 3 := u4x0 h.g0.c124 (neg2 b10) (neg2 b19) (neg2 b23)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  exact u3x3 h.g3.c450 (neg2 b76) (neg2 b78) b3

theorem d2851 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 15 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b26 : v 26 := u5x1 (d2182 v h) b4 (neg2 b57) (neg2 b52) b86
  have b74 : ¬ v 74 := u6x0 (d2623 v h) (neg2 b27) (neg2 b57) (neg2 b6) (neg2 b78) (neg2 b52)
  have b2 : ¬ v 2 := u4x0 h.g0.c51 (neg2 b5) (neg2 b26) (neg2 b27)
  exact u5x5 (d2372 v h) b75 b74 b4 b86 b2

theorem d2852 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 14 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u4x4 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14) (neg2 b16)

theorem d2853 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : ¬ v 15 := u4x0 (d2850 v h) b92 b4 b86
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b57 : ¬ v 57 := u4x0 (d2851 v h) b15 b4 b86
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b9 : ¬ v 9 := u4x1 h.g0.c11 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b14 : v 14 := u7x0 (d2813 v h) b102 b119 b136 b4 (neg2 b52) (neg2 b53)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b2 : v 2 := u5x4 (d2372 v h) b75 b74 b4 b86
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b96 : ¬ v 96 := u3x0 h.g4.c550 (neg2 b77) b9
  have b50 : ¬ v 50 := u7x5 (d2529 v h) b94 b96 (neg2 b6) (neg2 b78) (neg2 b52) (neg2 b5)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b91 : ¬ v 91 := u5x0 (d2852 v h) (neg2 b49) (neg2 b2) (neg2 b14) (neg2 b53)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b8 : v 8 := u4x0 (d1624 v h) (neg2 b78) (neg2 b52) b91
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  exact u4x4 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2854 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 74 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b20 : v 20 := u4x0 (d1986 v h) (neg2 b80) b85 b4
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  exact u9x9 (d2482 v h) (neg2 b53) (neg2 b20) (neg2 b19) (neg2 b74) b102 b119 b136 (neg2 b52) b4

theorem d2855 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : ¬ v 15 := u4x0 (d2850 v h) b92 b4 b86
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b74 : v 74 := u4x0 (d2853 v h) b92 b4 b86
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b80 : ¬ v 80 := u4x0 (d2854 v h) (neg2 b74) b4 b86
  have b3 : v 3 := u4x3 (d2701 v h) (neg2 b49) (neg2 b52) (neg2 b78)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : ¬ v 91 := u7x0 (d1644 v h) (neg2 b88) b137 (neg2 b3) (neg2 b78) (neg2 b74) (neg2 b52)
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d2856 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 15 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : v 92 := u3x0 (d2855 v h) b4 b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b135 : ¬ v 135 := u3x0 h.g6.c843 (neg2 b52) b4
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b14 : v 14 := u7x0 (d2813 v h) b102 b119 b136 b4 (neg2 b52) (neg2 b53)
  have b101 : ¬ v 101 := u3x0 h.g4.c593 (neg2 b52) b4
  have b57 : ¬ v 57 := u9x0 (d2357 v h) (neg2 b15) (neg2 b14) b101 b135 b118 b4 b86 (neg2 b88)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b94 : ¬ v 94 := u8x1 (d2812 v h) (neg2 b15) b102 b119 b136 b4 (neg2 b52) b86
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b2 : v 2 := u5x4 (d2372 v h) b75 b74 b4 b86
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b5 : ¬ v 5 := u4x1 h.g0.c21 (neg2 b2) (neg2 b14) (neg2 b15)
  have b25 : ¬ v 25 := u4x2 h.g0.c138 (neg2 b3) (neg2 b8) (neg2 b28)
  have b49 : ¬ v 49 := u3x1 h.g3.c484 (neg2 b88) b5
  have b81 : ¬ v 81 := u4x2 (d1409 v h) b25 (neg2 b58) b74
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b9 : ¬ v 9 := u4x1 h.g0.c13 (neg2 b7) (neg2 b8) (neg2 b10)
  exact u3x3 h.g4.c542 (neg2 b95) (neg2 b50) b9

theorem d2857 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b136 : ¬ v 136 := u3x0 h.g6.c851 (neg2 b78) b4
  have b119 : ¬ v 119 := u3x0 h.g5.c726 (neg2 b78) b4
  have b102 : ¬ v 102 := u3x0 h.g4.c601 (neg2 b78) b4
  have b14 : v 14 := u7x0 (d2813 v h) b102 b119 b136 b4 (neg2 b52) (neg2 b53)
  have b118 : ¬ v 118 := u3x0 h.g5.c718 (neg2 b52) b4
  have b74 : v 74 := u4x0 (d2856 v h) (neg2 b15) b4 b86
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b100 : ¬ v 100 := u5x1 (d1507 v h) (neg2 b49) (neg2 b14) (neg2 b15) (neg2 b88)
  have b2 : ¬ v 2 := u4x0 h.g0.c21 (neg2 b5) (neg2 b14) (neg2 b15)
  have b117 : ¬ v 117 := u3x0 h.g5.c709 (neg2 b49) b2
  have b134 : ¬ v 134 := u3x0 h.g6.c834 (neg2 b49) b2
  exact u7x7 (d2825 v h) b4 b134 b117 b100 b118 (neg2 b78) (neg2 b52)

theorem d2858 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr z)
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b92 : v 92 := u3x0 (d2855 v h) b4 b86
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b15 : ¬ v 15 := u3x0 (d2857 v h) b4 b86
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b57 : ¬ v 57 := u4x0 (d2851 v h) b15 b4 b86
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b7 : ¬ v 7 := u4x1 h.g0.c10 (neg2 b5) (neg2 b6) (neg2 b8)
  have b28 : v 28 := u3x2 h.g3.c520 (neg2 b92) (neg2 b58)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b138 : ¬ v 138 := u5x0 (d1604 v h) (neg2 b28) (neg2 b58) (neg2 b8) (neg2 b52)
  have b27 : ¬ v 27 := u4x2 h.g1.c145 (neg2 b6) (neg2 b8) (neg2 b28)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b81 : ¬ v 81 := u7x0 (d2375 v h) b27 b121 b104 b138 b15 (neg2 b53)
  have b3 : v 3 := u4x3 (d2701 v h) (neg2 b49) (neg2 b52) (neg2 b78)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b25 : ¬ v 25 := u4x2 h.g0.c138 (neg2 b3) (neg2 b8) (neg2 b28)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  have b64 : ¬ v 64 := u4x3 (d1505 v h) (neg2 b95) (neg2 b92) (neg2 b52)
  have b77 : ¬ v 77 := u5x2 (d2683 v h) b132 b115 (neg2 b49) b98
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : ¬ v 74 := u5x2 (d1689 v h) (neg2 b63) b120 (neg2 b88) (neg2 b78)
  exact u3x3 h.g2.c432 b74 b75 b76

theorem d2859 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 57 ∨ ¬ v 77 ∨ ¬ v 15 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b98 : ¬ v 98 := u2x0 (d2686 v h) (neg2 b50)
  have b115 : ¬ v 115 := u2x0 (d2687 v h) (neg2 b50)
  have b132 : ¬ v 132 := u2x0 (d2688 v h) (neg2 b50)
  have b25 : v 25 := u6x0 (d2669 v h) b115 b132 b98 (neg2 b57) b75
  have b13 : ¬ v 13 := u4x0 h.g1.c212 (neg2 b15) (neg2 b25) (neg2 b27)
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  exact u7x7 (d2707 v h) (neg2 b53) b13 b132 b97 (neg2 b77) b98 b115

theorem d2860 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 77 ∨ ¬ v 15 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b50 : ¬ v 50 := u5x0 (d2859 v h) (neg2 b57) (neg2 b77) (neg2 b15) b86
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  exact u4x4 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b15) (neg2 b17)

theorem d2861 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 15 ∨ v 92 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b4 : v 4 := u2x0 (d2858 v h) b86
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b2 : v 2 := u3x2 h.g3.c475 (neg2 b87) (neg2 b77)
  have b94 : ¬ v 94 := u4x0 (d2860 v h) (neg2 b77) (neg2 b15) b86
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b9 : ¬ v 9 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b10)
  have b96 : ¬ v 96 := u3x0 h.g4.c550 (neg2 b77) b9
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b50 : ¬ v 50 := u5x3 (d2149 v h) (neg2 b95) (neg2 b52) (neg2 b4) (neg2 b2)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b91 : ¬ v 91 := u8x1 (d2405 v h) b6 b138 b104 b121 b89 (neg2 b78) (neg2 b88)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b8 : v 8 := u4x0 (d1624 v h) (neg2 b78) (neg2 b52) b91
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  exact u4x4 h.g0.c7 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d2862 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 92 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b77 : ¬ v 77 := u4x0 (d2861 v h) (neg2 b15) b92 b86
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b3 : v 3 := u4x3 (d2701 v h) (neg2 b49) (neg2 b52) (neg2 b78)
  have b6 : ¬ v 6 := u4x1 h.g0.c107 (neg2 b3) (neg2 b13) (neg2 b15)
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b120 : v 120 := u9x5 (d1629 v h) (neg2 b74) b121 b104 b6 (neg2 b15) b138 (neg2 b78) (neg2 b88)
  have b61 : v 61 := u2x1 h.g5.c733 (neg2 b120)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g1.c242 (neg2 b13) (neg2 b15) (neg2 b37) (neg2 b39)

theorem d2863 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr z)
  have b4 : v 4 := u2x0 (d2858 v h) b86
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b15 : ¬ v 15 := u3x0 (d2862 v h) b92 b86
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b2 : ¬ v 2 := u4x0 h.g0.c6 (neg2 b5) (neg2 b4) (neg2 b6)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b3 : v 3 := u4x3 (d2701 v h) (neg2 b49) (neg2 b52) (neg2 b78)
  have b91 : ¬ v 91 := u7x0 (d1644 v h) (neg2 b88) b137 (neg2 b3) (neg2 b78) (neg2 b74) (neg2 b52)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u3x2 h.g3.c477 (neg2 b87) (neg2 b80)
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  exact u4x4 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19) (neg2 b20)

theorem d2864 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 15 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr z))
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b92 : v 92 := u2x0 (d2863 v h) b86
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b4 : v 4 := u2x0 (d2858 v h) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b3 : v 3 := u3x2 h.g3.c450 (neg2 b76) (neg2 b78)
  have b99 : ¬ v 99 := u2x0 (d2689 v h) (neg2 b77)
  have b116 : ¬ v 116 := u2x0 (d2690 v h) (neg2 b77)
  have b133 : ¬ v 133 := u2x0 (d2695 v h) (neg2 b77)
  have b2 : v 2 := u3x2 h.g3.c475 (neg2 b87) (neg2 b77)
  have b94 : ¬ v 94 := u4x0 (d2860 v h) (neg2 b77) (neg2 b15) b86
  have b7 : ¬ v 7 := u4x1 h.g0.c7 (neg2 b2) (neg2 b4) (neg2 b8)
  have b10 : v 10 := u4x0 (d1743 v h) b94 (neg2 b78) (neg2 b52)
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b9 : ¬ v 9 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b10)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b96 : ¬ v 96 := u3x0 h.g4.c550 (neg2 b77) b9
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b19 : v 19 := u8x0 (d2012 v h) b133 b99 b116 (neg2 b56) b97 b114 b131
  have b23 : v 23 := u3x2 h.g4.c545 (neg2 b95) (neg2 b56)
  exact u4x4 h.g0.c124 (neg2 b3) (neg2 b10) (neg2 b19) (neg2 b23)

theorem d2865 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr z)
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b76 : ¬ v 76 := u3x0 (d2864 v h) (neg2 b15) b86
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b3 : v 3 := u4x3 (d2701 v h) (neg2 b49) (neg2 b52) (neg2 b78)
  have b6 : ¬ v 6 := u4x1 h.g0.c107 (neg2 b3) (neg2 b13) (neg2 b15)
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b120 : v 120 := u9x5 (d1629 v h) (neg2 b74) b121 b104 b6 (neg2 b15) b138 (neg2 b78) (neg2 b88)
  have b61 : v 61 := u2x1 h.g5.c733 (neg2 b120)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g1.c242 (neg2 b13) (neg2 b15) (neg2 b37) (neg2 b39)

theorem d2866 (v : Nat → Prop) (h : Inputs v) : v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected z
  have b88 : v 88 := u2x0 (d2772 v h) b86
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b75 : ¬ v 75 := u2x0 (d2826 v h) b86
  have b51 : ¬ v 51 := u2x0 (d2848 v h) b86
  have b52 : v 52 := u2x1 h.g2.c422 b51
  have b85 : ¬ v 85 := u2x0 h.g3.c458 b51
  have b87 : v 87 := u3x2 h.g3.c457 b85 b86
  have b78 : v 78 := u2x1 h.g3.c474 (neg2 b87)
  have b4 : v 4 := u2x0 (d2858 v h) b86
  have b92 : v 92 := u2x0 (d2863 v h) b86
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b15 : ¬ v 15 := u2x0 (d2865 v h) b86
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b6 : v 6 := u6x0 (d1622 v h) (neg2 b78) (neg2 b52) b137 b103 b120
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b2 : ¬ v 2 := u4x0 h.g0.c6 (neg2 b5) (neg2 b4) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c10 (neg2 b5) (neg2 b6) (neg2 b8)
  have b77 : ¬ v 77 := u3x1 h.g3.c475 (neg2 b87) b2
  have b50 : ¬ v 50 := u3x1 h.g3.c517 (neg2 b92) b7
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b3 : v 3 := u4x3 (d2701 v h) (neg2 b49) (neg2 b52) (neg2 b78)
  have b63 : ¬ v 63 := u5x0 (d1689 v h) b120 (neg2 b74) (neg2 b88) (neg2 b78)
  have b81 : ¬ v 81 := u5x0 (d2756 v h) (neg2 b3) (neg2 b74) (neg2 b87) (neg2 b4)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : ¬ v 95 := u4x0 (d1505 v h) (neg2 b92) (neg2 b52) (neg2 b64)
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  exact u6x6 (d2623 v h) (neg2 b74) (neg2 b27) (neg2 b57) (neg2 b6) (neg2 b78) (neg2 b52)

theorem d2867 (v : Nat → Prop) (h : Inputs v) : v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected z
  have b86 : v 86 := u1x0 (d2866 v h) 
  exact u2x2 h.g3.c466 (neg2 b86) b52

theorem d2868 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b37 : v 37 := u3x2 h.g2.c447 (neg2 b75) (neg2 b62)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  exact u4x4 h.g1.c241 (neg2 b13) (neg2 b14) (neg2 b37) (neg2 b38)

theorem d2869 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 94 ∨ ¬ v 53 ∨ v 92 ∨ v 4 ∨ ¬ v 15 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b62 : ¬ v 62 := u4x0 (d2868 v h) (neg2 b13) (neg2 b14) (neg2 b75)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b91 : ¬ v 91 := u4x1 (d1402 v h) (neg2 b94) (neg2 b53) (neg2 b61)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  exact u4x4 h.g1.c201 (neg2 b14) (neg2 b15) (neg2 b20) (neg2 b21)

theorem d2870 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 15 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  exact u4x4 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13) (neg2 b15)

theorem d2871 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 96 ∨ ¬ v 14 ∨ v 4 ∨ ¬ v 13 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  exact u3x3 h.g2.c445 (neg2 b75) (neg2 b58) b25

theorem d2872 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 54 ∨ ¬ v 13 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  exact u5x5 (d1116 v h) (neg2 b86) (neg2 b13) (neg2 b43) (neg2 b54) (neg2 b64)

theorem d2873 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 4 ∨ ¬ v 90 ∨ ¬ v 15 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b81 : ¬ v 81 := u6x0 (d1990 v h) (neg2 b15) (neg2 b86) (neg2 b90) (neg2 b14) b4
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b94 : v 94 := u6x0 (d2871 v h) b96 (neg2 b14) b4 (neg2 b13) (neg2 b75)
  have b77 : ¬ v 77 := u6x0 (d1605 v h) (neg2 b90) (neg2 b14) (neg2 b15) b4 (neg2 b86)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b53 : ¬ v 53 := u7x2 (d2869 v h) (neg2 b90) (neg2 b94) b92 b4 (neg2 b15) (neg2 b75)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b64 : ¬ v 64 := u4x0 (d2872 v h) (neg2 b54) (neg2 b13) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b20 : ¬ v 20 := u4x3 (d1874 v h) b76 (neg2 b86) (neg2 b63)
  have b91 : ¬ v 91 := u5x0 (d1827 v h) (neg2 b94) (neg2 b75) (neg2 b86) (neg2 b63)
  have b80 : ¬ v 80 := u4x1 (d1483 v h) b20 (neg2 b86) b4
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2874 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 90 ∨ ¬ v 15 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b77 : ¬ v 77 := u6x0 (d1605 v h) (neg2 b90) (neg2 b14) (neg2 b15) b4 (neg2 b86)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b92 : v 92 := u5x0 (d2873 v h) b4 (neg2 b90) (neg2 b15) (neg2 b75)
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b64 : ¬ v 64 := u4x0 (d2823 v h) (neg2 b92) (neg2 b52) (neg2 b75)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  exact u4x4 (d1874 v h) b76 (neg2 b86) (neg2 b63) (neg2 b20)

theorem d2875 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 94 ∨ ¬ v 53 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g1.c238 (neg2 b16) (neg2 b17) (neg2 b34) (neg2 b35)

theorem d2876 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 90 ∨ ¬ v 15 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  exact u4x4 h.g1.c197 (neg2 b13) (neg2 b15) (neg2 b19) (neg2 b21)

theorem d2877 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 90 ∨ ¬ v 15 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b4 : v 4 := u4x0 (d2874 v h) (neg2 b90) (neg2 b15) (neg2 b75)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b14 : ¬ v 14 := u4x3 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b60 : ¬ v 60 := u4x3 (d1263 v h) (neg2 b75) (neg2 b4) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b95 : ¬ v 95 := u5x0 (d2149 v h) (neg2 b52) (neg2 b4) (neg2 b50) (neg2 b2)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b94 : ¬ v 94 := u4x1 (d2875 v h) (neg2 b91) (neg2 b53) (neg2 b59)
  have b31 : ¬ v 31 := u4x2 h.g1.c228 (neg2 b13) (neg2 b16) (neg2 b34)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  exact u4x4 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25) (neg2 b27)

theorem d2878 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 88 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b89 : ¬ v 89 := u3x0 (d2870 v h) (neg2 b15) (neg2 b75)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b4 : v 4 := u4x0 (d2874 v h) (neg2 b90) (neg2 b15) (neg2 b75)
  have b80 : ¬ v 80 := u4x0 (d2876 v h) (neg2 b90) (neg2 b15) (neg2 b75)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b91 : ¬ v 91 := u4x0 (d2877 v h) (neg2 b90) (neg2 b15) (neg2 b75)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  exact u4x4 h.g0.c7 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d2879 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 94 ∨ ¬ v 53 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b59 : ¬ v 59 := u4x3 (d2875 v h) (neg2 b91) (neg2 b94) (neg2 b53)
  have b61 : ¬ v 61 := u4x3 (d1402 v h) (neg2 b94) (neg2 b91) (neg2 b53)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b31 : v 31 := u3x2 h.g2.c446 (neg2 b75) (neg2 b60)
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  exact u5x5 (d1326 v h) (neg2 b62) (neg2 b75) (neg2 b31) (neg2 b32) (neg2 b86)

theorem d2880 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 4 ∨ v 88 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b79 : ¬ v 79 := u5x0 (d1818 v h) (neg2 b19) (neg2 b75) (neg2 b86) (neg2 b20)
  have b54 : ¬ v 54 := u5x0 (d1819 v h) (neg2 b19) (neg2 b75) (neg2 b86) (neg2 b20)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d2881 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 53 ∨ ¬ v 91 ∨ v 4 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b94 : ¬ v 94 := u4x1 (d2879 v h) (neg2 b91) (neg2 b53) (neg2 b75)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b57 : ¬ v 57 := u5x2 (d2364 v h) (neg2 b91) (neg2 b26) (neg2 b14) (neg2 b53)
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  exact u3x3 h.g2.c445 (neg2 b75) (neg2 b58) b25

theorem d2882 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 91 ∨ v 4 ∨ v 88 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b94 : ¬ v 94 := u4x1 (d2879 v h) (neg2 b91) (neg2 b53) (neg2 b75)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b79 : ¬ v 79 := u5x0 (d2881 v h) (neg2 b53) (neg2 b91) b4 (neg2 b75)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b5 : v 5 := u3x2 h.g3.c492 (neg2 b89) (neg2 b50)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  exact u6x6 (d2539 v h) (neg2 b2) (neg2 b26) (neg2 b14) b94 (neg2 b89) (neg2 b5)

theorem d2883 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 4 ∨ ¬ v 75 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b53 : ¬ v 53 := u5x0 (d2882 v h) (neg2 b91) b4 b88 (neg2 b75)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b13 : v 13 := u3x2 h.g2.c443 (neg2 b75) (neg2 b54)
  have b64 : ¬ v 64 := u4x0 (d2872 v h) (neg2 b54) (neg2 b13) (neg2 b75)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b94 : ¬ v 94 := u5x1 (d1827 v h) (neg2 b91) (neg2 b75) (neg2 b86) (neg2 b63)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b25 : ¬ v 25 := u5x1 (d1833 v h) (neg2 b54) (neg2 b26) (neg2 b75) (neg2 b86)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  exact u5x5 (d2573 v h) b25 b131 b114 b94 (neg2 b75)

theorem d2884 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b64 : ¬ v 64 := u4x0 (d2823 v h) (neg2 b92) (neg2 b52) (neg2 b75)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b19 : v 19 := u3x2 h.g2.c444 (neg2 b75) (neg2 b56)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  exact u5x5 (d1821 v h) (neg2 b19) (neg2 b75) (neg2 b86) (neg2 b20) (neg2 b63)

theorem d2885 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 88 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u2x0 (d2884 v h) (neg2 b75)
  have b80 : ¬ v 80 := u4x0 (d2880 v h) b4 b88 (neg2 b75)
  have b91 : ¬ v 91 := u4x0 (d2883 v h) b4 (neg2 b75) b88
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d2886 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 94 ∨ ¬ v 16 ∨ ¬ v 53 ∨ ¬ v 34 ∨ v 88 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b4 : v 4 := u3x0 (d2885 v h) b88 (neg2 b75)
  have b95 : ¬ v 95 := u5x0 (d2149 v h) (neg2 b52) (neg2 b4) (neg2 b50) (neg2 b2)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b60 : ¬ v 60 := u4x3 (d1263 v h) (neg2 b75) (neg2 b4) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b15 : ¬ v 15 := u3x0 (d2878 v h) b88 (neg2 b75)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b13 : v 13 := u3x0 (d2497 v h) (neg2 b79) (neg2 b75)
  have b31 : ¬ v 31 := u4x2 h.g1.c228 (neg2 b13) (neg2 b16) (neg2 b34)
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b25 : v 25 := u5x0 (d2573 v h) b131 b114 b94 (neg2 b75)
  have b6 : ¬ v 6 := u4x1 h.g0.c137 (neg2 b3) (neg2 b25) (neg2 b27)
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  exact u6x6 (d1858 v h) b6 b15 (neg2 b53) b121 (neg2 b79) (neg2 b52)

theorem d2887 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 91 ∨ v 88 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b4 : v 4 := u3x0 (d2885 v h) b88 (neg2 b75)
  have b60 : ¬ v 60 := u4x3 (d1263 v h) (neg2 b75) (neg2 b4) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b50 : v 50 := u2x1 h.g2.c441 (neg2 b75)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b95 : ¬ v 95 := u5x0 (d2149 v h) (neg2 b52) (neg2 b4) (neg2 b50) (neg2 b2)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b94 : ¬ v 94 := u4x1 (d2879 v h) (neg2 b91) (neg2 b53) (neg2 b75)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b90 : ¬ v 90 := u7x0 (d2886 v h) b94 (neg2 b16) (neg2 b53) (neg2 b34) b88 (neg2 b75)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  exact u5x5 (d2528 v h) (neg2 b81) (neg2 b6) (neg2 b89) (neg2 b3) (neg2 b75)

theorem d2888 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 4 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  exact u5x5 (d1653 v h) (neg2 b75) (neg2 b14) (neg2 b52) (neg2 b54) (neg2 b4)

theorem d2889 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b92 : ¬ v 92 := u2x0 (d2884 v h) (neg2 b75)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b15 : ¬ v 15 := u3x0 (d2878 v h) b88 (neg2 b75)
  have b4 : v 4 := u3x0 (d2885 v h) b88 (neg2 b75)
  have b60 : ¬ v 60 := u4x3 (d1263 v h) (neg2 b75) (neg2 b4) (neg2 b86)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b54 : ¬ v 54 := u3x0 (d2888 v h) (neg2 b4) (neg2 b75)
  have b53 : v 53 := u2x0 h.g2.c423 b54
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b91 : ¬ v 91 := u4x1 (d2887 v h) (neg2 b53) b88 (neg2 b75)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b138 : ¬ v 138 := u5x0 (d1766 v h) (neg2 b80) (neg2 b86) (neg2 b53) (neg2 b90)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b121 : v 121 := u6x3 (d1260 v h) b15 (neg2 b53) (neg2 b79) b138 b104
  have b6 : ¬ v 6 := u4x1 h.g0.c122 (neg2 b3) (neg2 b19) (neg2 b21)
  exact u3x3 h.g5.c743 (neg2 b121) (neg2 b52) b6

theorem d2890 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 26 ∨ v 94 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b131 : ¬ v 131 := u2x0 h.g6.c808 b63
  have b25 : ¬ v 25 := u5x1 (d1832 v h) (neg2 b64) (neg2 b26) (neg2 b75) (neg2 b86)
  have b58 : ¬ v 58 := u3x1 h.g2.c445 (neg2 b75) b25
  have b114 : v 114 := u5x2 (d2573 v h) b25 b131 b94 (neg2 b75)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  exact u3x3 h.g5.c688 (neg2 b114) (neg2 b57) b25

theorem d2891 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 4 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b88 : v 88 := u2x0 (d2889 v h) (neg2 b75)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b94 : ¬ v 94 := u4x1 (d2879 v h) (neg2 b91) (neg2 b53) (neg2 b75)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b63 : v 63 := u4x0 (d2890 v h) (neg2 b26) b94 (neg2 b75)
  have b57 : ¬ v 57 := u4x1 (d1399 v h) (neg2 b63) (neg2 b88) (neg2 b91)
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b62 : ¬ v 62 := u4x2 (d1615 v h) (neg2 b75) (neg2 b86) (neg2 b58)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  exact u5x5 (d1834 v h) (neg2 b88) (neg2 b40) (neg2 b61) (neg2 b46) (neg2 b63)

theorem d2892 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b63 : ¬ v 63 := u5x4 (d1821 v h) (neg2 b19) (neg2 b75) (neg2 b86) (neg2 b20)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b43 : v 43 := u3x2 h.g3.c448 (neg2 b75) (neg2 b64)
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  exact u4x4 h.g2.c316 (neg2 b19) (neg2 b20) (neg2 b43) (neg2 b44)

theorem d2893 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b92 : ¬ v 92 := u2x0 (d2884 v h) (neg2 b75)
  have b91 : ¬ v 91 := u3x0 (d2891 v h) b4 (neg2 b75)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  exact u3x3 (d2892 v h) (neg2 b19) (neg2 b20) (neg2 b75)

theorem d2895 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 91 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b88 : v 88 := u2x0 (d2889 v h) (neg2 b75)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  exact u6x6 (d1614 v h) (neg2 b57) (neg2 b91) (neg2 b75) (neg2 b88) (neg2 b28) (neg2 b86)

theorem d2896 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b4 : v 4 := u2x0 (d2893 v h) (neg2 b75)
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b25 : v 25 := u3x2 h.g2.c445 (neg2 b75) (neg2 b58)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  exact u4x4 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b25) (neg2 b26)

theorem d2897 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected z)
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b3 : v 3 := u3x2 h.g2.c442 (neg2 b75) (neg2 b52)
  have b92 : ¬ v 92 := u2x0 (d2884 v h) (neg2 b75)
  have b88 : v 88 := u2x0 (d2889 v h) (neg2 b75)
  have b4 : v 4 := u2x0 (d2893 v h) (neg2 b75)
  have b60 : ¬ v 60 := u4x3 (d1263 v h) (neg2 b75) (neg2 b4) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b58 : ¬ v 58 := u2x0 (d2896 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b91 : ¬ v 91 := u3x1 (d2895 v h) (neg2 b57) (neg2 b75)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u3x0 (d2495 v h) (neg2 b80) (neg2 b75)
  have b20 : ¬ v 20 := u4x3 h.g0.c121 (neg2 b3) (neg2 b4) (neg2 b19)
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b31 : ¬ v 31 := u4x2 h.g1.c287 (neg2 b19) (neg2 b21) (neg2 b33)
  have b25 : ¬ v 25 := u4x2 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b27)
  have b114 : ¬ v 114 := u3x0 h.g5.c689 (neg2 b59) b31
  have b131 : ¬ v 131 := u3x0 h.g6.c814 (neg2 b59) b31
  have b94 : v 94 := u5x3 (d2573 v h) b25 b131 b114 (neg2 b75)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u5x5 (d1491 v h) (neg2 b55) (neg2 b35) (neg2 b94) (neg2 b33) (neg2 b88)

theorem d2898 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 53 ∨ v 88 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b59 : ¬ v 59 := u4x3 (d2875 v h) (neg2 b91) (neg2 b94) (neg2 b53)
  have b61 : ¬ v 61 := u4x3 (d1402 v h) (neg2 b94) (neg2 b91) (neg2 b53)
  have b74 : ¬ v 74 := u4x1 (d1271 v h) (neg2 b91) (neg2 b53) (neg2 b57)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b39 : ¬ v 39 := u4x3 h.g0.c81 (neg2 b2) (neg2 b5) (neg2 b38)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b104 : ¬ v 104 := u3x0 h.g5.c622 (neg2 b62) b39
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  exact u6x6 (d1260 v h) b15 (neg2 b53) (neg2 b79) b121 b138 b104

theorem d2899 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 15 ∨ v 94 ∨ ¬ v 53 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b81 : ¬ v 81 := u6x0 (d1990 v h) (neg2 b15) (neg2 b86) (neg2 b90) (neg2 b14) b4
  have b77 : ¬ v 77 := u6x0 (d1605 v h) (neg2 b90) (neg2 b14) (neg2 b15) b4 (neg2 b86)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b59 : ¬ v 59 := u4x1 (d1005 v h) (neg2 b53) (neg2 b91) (neg2 b74)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b62 : ¬ v 62 := u4x1 (d1396 v h) (neg2 b95) (neg2 b86) (neg2 b60)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g1.c243 (neg2 b13) (neg2 b16) (neg2 b37) (neg2 b40)

theorem d2900 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 53 ∨ v 88 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b94 : ¬ v 94 := u5x0 (d2898 v h) (neg2 b53) b88 b4 (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b90 : ¬ v 90 := u6x0 (d2899 v h) (neg2 b15) b94 (neg2 b53) b4 (neg2 b91)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b57 : ¬ v 57 := u5x2 (d2364 v h) (neg2 b91) (neg2 b26) (neg2 b14) (neg2 b53)
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  exact u3x3 h.g3.c495 (neg2 b89) (neg2 b58) b27

theorem d2901 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 79 ∨ ¬ v 53 ∨ v 88 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b94 : ¬ v 94 := u5x0 (d2898 v h) (neg2 b53) b88 b4 (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b57 : ¬ v 57 := u5x2 (d2364 v h) (neg2 b91) (neg2 b26) (neg2 b14) (neg2 b53)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b15 : ¬ v 15 := u5x0 (d2900 v h) (neg2 b53) b88 b4 (neg2 b91)
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b49 : ¬ v 49 := u5x1 (d2852 v h) (neg2 b91) (neg2 b2) (neg2 b14) (neg2 b53)
  have b5 : v 5 := u4x3 (d2032 v h) b49 b88 b75
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b138 : ¬ v 138 := u8x1 (d2665 v h) (neg2 b26) (neg2 b2) (neg2 b5) (neg2 b76) b94 (neg2 b13) (neg2 b14)
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2902 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 53 ∨ v 88 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b94 : ¬ v 94 := u5x0 (d2898 v h) (neg2 b53) b88 b4 (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b74 : v 74 := u6x0 (d2901 v h) (neg2 b79) (neg2 b53) b88 b4 (neg2 b91)
  have b59 : ¬ v 59 := u4x1 (d1005 v h) (neg2 b53) (neg2 b91) (neg2 b74)
  have b81 : ¬ v 81 := u3x0 (d2542 v h) (neg2 b74) b25
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u4x1 (d1396 v h) (neg2 b95) (neg2 b86) (neg2 b60)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g1.c243 (neg2 b13) (neg2 b16) (neg2 b37) (neg2 b40)

theorem d2903 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 88 ∨ ¬ v 91 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b94 : ¬ v 94 := u5x0 (d2898 v h) (neg2 b53) b88 b4 (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b79 : ¬ v 79 := u5x0 (d2902 v h) (neg2 b53) b88 b4 (neg2 b91)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b74 : ¬ v 74 := u4x3 (d1005 v h) (neg2 b53) (neg2 b59) (neg2 b91)
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b49 : ¬ v 49 := u5x1 (d2852 v h) (neg2 b91) (neg2 b2) (neg2 b14) (neg2 b53)
  have b5 : ¬ v 5 := u6x5 (d2539 v h) (neg2 b2) (neg2 b26) (neg2 b14) b94 (neg2 b89)
  exact u4x4 (d2032 v h) b49 b88 b75 b5

theorem d2904 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 74 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b43 : ¬ v 43 := u4x2 h.g1.c257 (neg2 b13) (neg2 b15) (neg2 b45)
  have b64 : ¬ v 64 := u5x2 (d1574 v h) (neg2 b86) (neg2 b45) (neg2 b15) (neg2 b54)
  have b63 : ¬ v 63 := u3x1 h.g2.c440 (neg2 b74) b43
  exact u2x2 h.g2.c428 b63 b64

theorem d2905 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 90 ∨ ¬ v 94 ∨ ¬ v 54 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2659 v h) (neg2 b54) (neg2 b79)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b77 : ¬ v 77 := u6x0 (d1605 v h) (neg2 b90) (neg2 b14) (neg2 b15) b4 (neg2 b86)
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b74 : v 74 := u3x0 h.g2.c432 b75 b76
  have b26 : ¬ v 26 := u6x3 (d2616 v h) b76 (neg2 b14) (neg2 b79) (neg2 b57) b75
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b100 : ¬ v 100 := u3x0 h.g4.c588 (neg2 b57) b26
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  have b117 : ¬ v 117 := u3x0 h.g5.c713 (neg2 b57) b26
  have b59 : ¬ v 59 := u4x0 (d2767 v h) (neg2 b91) (neg2 b94) (neg2 b49)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b102 : ¬ v 102 := u2x0 h.g4.c599 b82
  have b45 : ¬ v 45 := u5x0 (d2904 v h) (neg2 b74) (neg2 b15) (neg2 b13) (neg2 b54)
  have b84 : ¬ v 84 := u3x1 h.g3.c506 (neg2 b90) b45
  have b136 : ¬ v 136 := u2x0 h.g6.c849 b84
  have b119 : v 119 := u8x5 (d1218 v h) b4 (neg2 b52) b117 b100 b134 b136 b102
  have b83 : v 83 := u2x1 h.g5.c724 (neg2 b119)
  have b39 : v 39 := u3x2 h.g3.c505 (neg2 b90) (neg2 b83)
  have b37 : ¬ v 37 := u4x2 h.g1.c242 (neg2 b13) (neg2 b15) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g1.c246 (neg2 b14) (neg2 b15) (neg2 b39)
  have b61 : ¬ v 61 := u3x1 h.g2.c439 (neg2 b74) b37
  have b62 : ¬ v 62 := u3x1 h.g3.c472 (neg2 b86) b38
  exact u2x2 h.g2.c427 b61 b62

theorem d2906 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 13 ∨ ¬ v 79 ∨ ¬ v 57 ∨ ¬ v 14 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b76 : v 76 := u6x0 (d2616 v h) (neg2 b14) (neg2 b79) (neg2 b26) (neg2 b57) b75
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b114 : ¬ v 114 := u3x0 h.g5.c688 (neg2 b57) b25
  have b97 : ¬ v 97 := u3x0 h.g4.c563 (neg2 b57) b25
  have b131 : ¬ v 131 := u3x0 h.g6.c813 (neg2 b57) b25
  have b2 : v 2 := u4x0 (d1293 v h) b4 (neg2 b77) (neg2 b86)
  have b50 : ¬ v 50 := u5x0 (d2713 v h) (neg2 b77) b131 b114 b97
  have b49 : ¬ v 49 := u5x3 (d2052 v h) (neg2 b91) (neg2 b57) (neg2 b26) (neg2 b2)
  exact u2x2 h.g2.c421 b49 b50

theorem d2907 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 104 ∨ v 138 ∨ v 121 ∨ v 15 ∨ ¬ v 79 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b120 : ¬ v 120 := u3x0 h.g5.c738 (neg2 b57) b27
  have b137 : ¬ v 137 := u3x0 h.g6.c863 (neg2 b57) b27
  have b103 : ¬ v 103 := u3x0 h.g5.c613 (neg2 b57) b27
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2908 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 27 ∨ ¬ v 21 ∨ ¬ v 57 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b98 : ¬ v 98 := u2x0 (d2686 v h) (neg2 b50)
  have b115 : ¬ v 115 := u2x0 (d2687 v h) (neg2 b50)
  have b132 : ¬ v 132 := u2x0 (d2688 v h) (neg2 b50)
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b25 : v 25 := u6x0 (d2669 v h) b115 b132 b98 (neg2 b57) b75
  exact u4x4 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25) (neg2 b27)

theorem d2909 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 94 ∨ ¬ v 54 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b15 : ¬ v 15 := u6x0 (d2905 v h) (neg2 b90) (neg2 b94) (neg2 b54) b4 (neg2 b91)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b21 : v 21 := u7x0 (d2221 v h) (neg2 b55) b15 (neg2 b79) b138 b104 b121
  have b27 : v 27 := u7x0 (d2907 v h) b104 b138 b121 b15 (neg2 b79) (neg2 b57)
  have b50 : ¬ v 50 := u5x0 (d2908 v h) (neg2 b27) (neg2 b21) (neg2 b57) (neg2 b55)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b59 : ¬ v 59 := u4x0 (d2767 v h) (neg2 b91) (neg2 b94) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g0.c55 (neg2 b7) (neg2 b27) (neg2 b28)
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b137 : ¬ v 137 := u3x0 h.g6.c859 (neg2 b49) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2910 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 88 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b53 : ¬ v 53 := u4x0 (d2903 v h) b88 (neg2 b91) b4
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b90 : ¬ v 90 := u5x0 (d2909 v h) (neg2 b94) (neg2 b54) b4 (neg2 b91)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b63 : ¬ v 63 := u4x3 (d1825 v h) (neg2 b59) (neg2 b94) (neg2 b91)
  have b49 : ¬ v 49 := u4x3 (d2767 v h) (neg2 b59) (neg2 b91) (neg2 b94)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b5 : v 5 := u4x3 (d2032 v h) b49 b88 b75
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  exact u4x4 h.g0.c96 (neg2 b2) (neg2 b5) (neg2 b44) (neg2 b45)

theorem d2912 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 58 ∨ v 25 ∨ ¬ v 17 ∨ v 94 ∨ ¬ v 14 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b98 : ¬ v 98 := u3x0 h.g4.c571 (neg2 b58) b25
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b81 : ¬ v 81 := u4x2 (d1409 v h) b25 (neg2 b58) b74
  have b9 : ¬ v 9 := u4x1 h.g0.c23 (neg2 b2) (neg2 b14) (neg2 b17)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b49 : ¬ v 49 := u5x3 (d2683 v h) b132 b115 (neg2 b77) b98
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b50 : v 50 := u2x1 h.g2.c421 b49
  exact u3x3 h.g4.c542 (neg2 b95) (neg2 b50) b9

theorem d2913 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 88 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b94 : ¬ v 94 := u4x0 (d2910 v h) b88 b4 (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b53 : ¬ v 53 := u4x0 (d2903 v h) b88 (neg2 b91) b4
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b13 : v 13 := u3x0 (d2659 v h) (neg2 b54) (neg2 b79)
  have b17 : v 17 := u4x0 (d2629 v h) (neg2 b54) b94 (neg2 b79)
  have b57 : ¬ v 57 := u7x3 (d2906 v h) (neg2 b26) (neg2 b13) (neg2 b79) (neg2 b14) b4 (neg2 b91)
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b74 : v 74 := u7x0 (d2912 v h) (neg2 b58) b25 (neg2 b17) b94 (neg2 b14) b4
  have b81 : ¬ v 81 := u3x0 (d2542 v h) (neg2 b74) b25
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b64 : ¬ v 64 := u5x0 (d1459 v h) (neg2 b17) (neg2 b95) (neg2 b14) (neg2 b86)
  have b62 : ¬ v 62 := u5x0 (d1458 v h) (neg2 b17) (neg2 b95) (neg2 b14) (neg2 b86)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b46 : v 46 := u3x2 h.g3.c515 (neg2 b91) (neg2 b63)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b40 : v 40 := u3x2 h.g3.c514 (neg2 b91) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g2.c408 (neg2 b37) (neg2 b40) (neg2 b43) (neg2 b46)

theorem d2914 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 89 ∨ ¬ v 26 ∨ ¬ v 14 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b5 : ¬ v 5 := u4x1 h.g0.c21 (neg2 b2) (neg2 b14) (neg2 b15)
  have b49 : ¬ v 49 := u7x5 (d2118 v h) (neg2 b26) (neg2 b91) (neg2 b15) (neg2 b89) (neg2 b14) (neg2 b2)
  exact u4x4 (d2032 v h) b49 b88 b75 b5

theorem d2915 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 88 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b79 : ¬ v 79 := u4x0 (d2913 v h) b88 b4 (neg2 b91)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b94 : ¬ v 94 := u4x0 (d2910 v h) b88 b4 (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b53 : ¬ v 53 := u4x0 (d2903 v h) b88 (neg2 b91) b4
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b27 : ¬ v 27 := u4x3 h.g1.c216 (neg2 b14) (neg2 b15) (neg2 b26)
  have b58 : ¬ v 58 := u3x1 h.g3.c495 (neg2 b89) b27
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b2 : ¬ v 2 := u7x0 (d2914 v h) (neg2 b15) (neg2 b89) (neg2 b26) (neg2 b14) b88 (neg2 b91)
  have b74 : v 74 := u4x1 (d1806 v h) b2 (neg2 b86) b4
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u4x4 h.g2.c333 (neg2 b25) (neg2 b28) (neg2 b31) (neg2 b34)

theorem d2916 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 57 ∨ ¬ v 89 ∨ ¬ v 26 ∨ v 94 ∨ ¬ v 14 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b49 : ¬ v 49 := u5x3 (d2052 v h) (neg2 b91) (neg2 b57) (neg2 b26) (neg2 b2)
  have b5 : ¬ v 5 := u6x5 (d2539 v h) (neg2 b2) (neg2 b26) (neg2 b14) b94 (neg2 b89)
  exact u4x4 (d2032 v h) b49 b88 b75 b5

theorem d2917 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 88 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b79 : ¬ v 79 := u4x0 (d2913 v h) b88 b4 (neg2 b91)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  have b94 : ¬ v 94 := u4x0 (d2910 v h) b88 b4 (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b53 : ¬ v 53 := u4x0 (d2903 v h) b88 (neg2 b91) b4
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b2 : ¬ v 2 := u8x0 (d2916 v h) (neg2 b57) (neg2 b89) (neg2 b26) b94 (neg2 b14) b88 (neg2 b91)
  have b74 : v 74 := u4x1 (d1806 v h) b2 (neg2 b86) b4
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u4x4 h.g2.c333 (neg2 b25) (neg2 b28) (neg2 b31) (neg2 b34)

theorem d2918 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b53 : ¬ v 53 := u4x0 (d2903 v h) b88 (neg2 b91) b4
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b94 : ¬ v 94 := u4x0 (d2910 v h) b88 b4 (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b79 : ¬ v 79 := u4x0 (d2913 v h) b88 b4 (neg2 b91)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b15 : ¬ v 15 := u4x0 (d2915 v h) b88 b4 (neg2 b91)
  have b57 : ¬ v 57 := u4x0 (d2917 v h) b88 b4 (neg2 b91)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b27 : v 27 := u3x2 h.g3.c495 (neg2 b89) (neg2 b58)
  have b64 : ¬ v 64 := u5x0 (d1480 v h) (neg2 b27) (neg2 b89) (neg2 b26) (neg2 b86)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b74 : ¬ v 74 := u4x1 (d1481 v h) (neg2 b91) (neg2 b63) (neg2 b59)
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b5 : ¬ v 5 := u6x5 (d2539 v h) (neg2 b2) (neg2 b26) (neg2 b14) b94 (neg2 b89)
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b49 : v 49 := u4x0 (d2032 v h) b88 b75 b5
  have b122 : ¬ v 122 := u3x0 h.g6.c750 (neg2 b77) b5
  have b105 : ¬ v 105 := u3x0 h.g5.c625 (neg2 b77) b5
  have b120 : ¬ v 120 := u3x0 h.g5.c734 (neg2 b49) b5
  have b103 : ¬ v 103 := u3x0 h.g4.c609 (neg2 b49) b5
  exact u9x9 (d1170 v h) b5 b120 b103 b122 b105 b15 (neg2 b49) (neg2 b77) (neg2 b54)

theorem d2919 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b59 : ¬ v 59 := u4x3 (d2875 v h) (neg2 b91) (neg2 b94) (neg2 b53)
  have b61 : ¬ v 61 := u4x3 (d1402 v h) (neg2 b94) (neg2 b91) (neg2 b53)
  have b15 : ¬ v 15 := u5x3 (d2148 v h) (neg2 b94) (neg2 b21) (neg2 b55) (neg2 b53)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b103 : ¬ v 103 := u2x0 h.g4.c608 b59
  have b120 : ¬ v 120 := u2x0 h.g5.c733 b61
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b50 : ¬ v 50 := u5x0 (d2908 v h) (neg2 b27) (neg2 b21) (neg2 b57) (neg2 b55)
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  exact u5x5 (d1366 v h) (neg2 b91) (neg2 b88) (neg2 b57) (neg2 b49) (neg2 b5)

theorem d2920 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 58 ∨ ¬ v 5 ∨ v 137 ∨ v 103 ∨ v 120 ∨ ¬ v 13 ∨ v 15 ∨ ¬ v 79 ∨ v 94 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b103 : ¬ v 103 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b138 : ¬ v 138 := u8x1 (d2665 v h) (neg2 b26) (neg2 b2) (neg2 b5) (neg2 b76) b94 (neg2 b13) (neg2 b14)
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2921 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b88 : v 88 := u3x0 (d2918 v h) b4 (neg2 b91)
  have b94 : ¬ v 94 := u3x0 (d2919 v h) (neg2 b88) (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b15 : ¬ v 15 := u6x1 (d2899 v h) (neg2 b90) b94 (neg2 b53) b4 (neg2 b91)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b57 : ¬ v 57 := u5x2 (d2364 v h) (neg2 b91) (neg2 b26) (neg2 b14) (neg2 b53)
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b74 : v 74 := u11x0 (d2920 v h) (neg2 b58) (neg2 b5) b137 b103 b120 (neg2 b13) b15 (neg2 b79) b94 b4
  have b59 : ¬ v 59 := u4x1 (d1005 v h) (neg2 b53) (neg2 b91) (neg2 b74)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b81 : ¬ v 81 := u3x0 (d2542 v h) (neg2 b74) b25
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b62 : ¬ v 62 := u4x1 (d1396 v h) (neg2 b95) (neg2 b86) (neg2 b60)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g2.c302 (neg2 b19) (neg2 b21) (neg2 b37) (neg2 b39)

theorem d2922 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b88 : v 88 := u3x0 (d2918 v h) b4 (neg2 b91)
  have b94 : ¬ v 94 := u3x0 (d2919 v h) (neg2 b88) (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b74 : ¬ v 74 := u4x1 (d1271 v h) (neg2 b91) (neg2 b53) (neg2 b57)
  have b50 : ¬ v 50 := u5x0 (d2908 v h) (neg2 b27) (neg2 b21) (neg2 b57) (neg2 b55)
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b49 : v 49 := u2x0 h.g2.c421 b50
  exact u5x5 (d2052 v h) (neg2 b91) (neg2 b57) (neg2 b26) (neg2 b49) (neg2 b2)

theorem d2923 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 50 ∨ ¬ v 77 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b132 : ¬ v 132 := u2x0 (d2688 v h) (neg2 b50)
  have b115 : ¬ v 115 := u2x0 (d2687 v h) (neg2 b50)
  have b98 : ¬ v 98 := u2x0 (d2686 v h) (neg2 b50)
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  exact u7x7 (d2707 v h) (neg2 b53) b13 b132 b97 (neg2 b77) b98 b115

theorem d2924 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b32 : v 32 := u3x2 h.g3.c471 (neg2 b86) (neg2 b60)
  have b35 : v 35 := u3x2 h.g4.c546 (neg2 b95) (neg2 b60)
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b9) (neg2 b32) (neg2 b35)

theorem d2925 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b41 : v 41 := u3x2 h.g4.c547 (neg2 b95) (neg2 b62)
  exact u4x4 h.g0.c83 (neg2 b2) (neg2 b9) (neg2 b38) (neg2 b41)

theorem d2926 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 74 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b57 : ¬ v 57 := u3x0 (d2922 v h) b4 (neg2 b91)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b90 : ¬ v 90 := u3x0 (d2921 v h) b4 (neg2 b91)
  have b88 : v 88 := u3x0 (d2918 v h) b4 (neg2 b91)
  have b94 : ¬ v 94 := u3x0 (d2919 v h) (neg2 b88) (neg2 b91)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b49 : ¬ v 49 := u5x1 (d2852 v h) (neg2 b91) (neg2 b2) (neg2 b14) (neg2 b53)
  have b81 : ¬ v 81 := u7x3 (d1471 v h) (neg2 b77) b90 (neg2 b58) (neg2 b14) (neg2 b86) b4
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b60 : ¬ v 60 := u4x0 (d2924 v h) (neg2 b9) (neg2 b95) (neg2 b2)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b62 : ¬ v 62 := u4x0 (d2925 v h) (neg2 b9) (neg2 b95) (neg2 b2)
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u5x5 (d1988 v h) (neg2 b91) (neg2 b39) (neg2 b33) (neg2 b61) (neg2 b59)

theorem d2927 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 74 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b14 : ¬ v 14 := u4x0 (d2926 v h) b74 b4 (neg2 b91)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b57 : ¬ v 57 := u3x0 (d2922 v h) b4 (neg2 b91)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b90 : ¬ v 90 := u3x0 (d2921 v h) b4 (neg2 b91)
  have b88 : v 88 := u3x0 (d2918 v h) b4 (neg2 b91)
  have b94 : ¬ v 94 := u3x0 (d2919 v h) (neg2 b88) (neg2 b91)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b13 : v 13 := u4x0 (d2923 v h) (neg2 b50) (neg2 b77) (neg2 b53)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b27 : ¬ v 27 := u8x1 (d1611 v h) (neg2 b77) b90 b15 b54 b4 (neg2 b26) (neg2 b86)
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b81 : ¬ v 81 := u7x0 (d2375 v h) b27 b121 b104 b138 b15 (neg2 b53)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b9 : v 9 := u3x2 h.g4.c542 (neg2 b95) (neg2 b50)
  have b60 : ¬ v 60 := u4x0 (d2924 v h) (neg2 b9) (neg2 b95) (neg2 b2)
  have b62 : ¬ v 62 := u4x0 (d2925 v h) (neg2 b9) (neg2 b95) (neg2 b2)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b61 : v 61 := u2x0 h.g2.c427 b62
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  exact u5x5 (d1988 v h) (neg2 b91) (neg2 b39) (neg2 b33) (neg2 b61) (neg2 b59)

theorem d2928 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b88 : v 88 := u3x0 (d2918 v h) b4 (neg2 b91)
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b50 : ¬ v 50 := u4x0 (d2927 v h) b74 b4 (neg2 b91)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  exact u7x7 (d1916 v h) (neg2 b91) (neg2 b86) (neg2 b88) (neg2 b7) (neg2 b5) b4 (neg2 b2)

theorem d2929 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 74 ∨ ¬ v 21 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g3.c489 (neg2 b88) (neg2 b61)
  have b37 : v 37 := u3x2 h.g2.c439 (neg2 b74) (neg2 b61)
  exact u4x4 h.g2.c302 (neg2 b19) (neg2 b21) (neg2 b37) (neg2 b39)

theorem d2930 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b88 : v 88 := u3x0 (d2918 v h) b4 (neg2 b91)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b94 : ¬ v 94 := u3x0 (d2919 v h) (neg2 b88) (neg2 b91)
  have b57 : ¬ v 57 := u3x0 (d2922 v h) b4 (neg2 b91)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b74 : v 74 := u3x0 (d2928 v h) b4 (neg2 b91)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b59 : ¬ v 59 := u4x1 (d1005 v h) (neg2 b53) (neg2 b91) (neg2 b74)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b61 : ¬ v 61 := u5x0 (d2929 v h) (neg2 b19) (neg2 b74) (neg2 b21) (neg2 b88)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b95 : ¬ v 95 := u4x0 (d1396 v h) (neg2 b62) (neg2 b86) (neg2 b60)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : v 25 := u4x2 (d2730 v h) (neg2 b81) (neg2 b58) (neg2 b49)
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  exact u7x7 (d2375 v h) (neg2 b81) b27 b121 b104 b138 b15 (neg2 b53)

theorem d2931 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 94 ∨ v 74 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b59 : ¬ v 59 := u4x3 (d2875 v h) (neg2 b91) (neg2 b94) (neg2 b53)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b49 : ¬ v 49 := u6x0 (d1387 v h) (neg2 b5) b74 (neg2 b76) (neg2 b86) (neg2 b60)
  have b19 : ¬ v 19 := u4x2 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b23)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  exact u4x4 (d2534 v h) b19 (neg2 b50) (neg2 b55) b75

theorem d2932 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 54 ∨ ¬ v 57 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b5 : v 5 := u4x3 (d2032 v h) b49 b88 b75
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b21 : v 21 := u7x0 (d2221 v h) (neg2 b55) b15 (neg2 b79) b138 b104 b121
  have b27 : v 27 := u7x0 (d2907 v h) b104 b138 b121 b15 (neg2 b79) (neg2 b57)
  exact u5x5 (d2908 v h) (neg2 b50) (neg2 b27) (neg2 b21) (neg2 b57) (neg2 b55)

theorem d2933 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 74 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b53 : ¬ v 53 := u5x0 (d2931 v h) (neg2 b94) b74 b88 (neg2 b91)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b49 : v 49 := u5x0 (d2932 v h) (neg2 b54) (neg2 b57) b88 (neg2 b91)
  have b3 : v 3 := u4x2 (d2696 v h) (neg2 b49) (neg2 b52) (neg2 b77)
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d2934 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 53 ∨ v 74 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b94 : ¬ v 94 := u4x0 (d2933 v h) b74 b88 (neg2 b91)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b5 : v 5 := u4x3 (d2032 v h) b49 b88 b75
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b13 : v 13 := u4x0 (d2923 v h) (neg2 b50) (neg2 b77) (neg2 b53)
  have b95 : ¬ v 95 := u5x0 (d2149 v h) (neg2 b52) (neg2 b4) (neg2 b50) (neg2 b2)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b21 : ¬ v 21 := u4x1 h.g1.c272 (neg2 b19) (neg2 b25) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g1.c212 (neg2 b13) (neg2 b25) (neg2 b27)
  exact u7x7 (d2221 v h) b21 (neg2 b55) b15 (neg2 b79) b138 b104 b121

theorem d2935 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 15 ∨ ¬ v 79 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  exact u6x6 (d1858 v h) b6 b15 (neg2 b53) b121 (neg2 b79) (neg2 b52)

theorem d2936 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 6 ∨ v 89 ∨ v 105 ∨ v 139 ∨ v 122 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 53 ∨ v 94 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b15 : ¬ v 15 := u4x2 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b16)
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b28 : v 28 := u3x2 h.g3.c512 (neg2 b91) (neg2 b57)
  have b81 : ¬ v 81 := u6x3 (d1374 v h) (neg2 b57) (neg2 b7) (neg2 b91) (neg2 b5) b89
  have b27 : ¬ v 27 := u4x2 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b28)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b138 : v 138 := u10x1 (d1747 v h) (neg2 b58) (neg2 b4) (neg2 b86) b139 b105 b122 b15 (neg2 b6) (neg2 b53)
  exact u3x3 h.g6.c871 (neg2 b138) (neg2 b58) b27

theorem d2937 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 53 ∨ v 94 ∨ ¬ v 77 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b16 : v 16 := u3x2 h.g3.c511 (neg2 b91) (neg2 b53)
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b15 : ¬ v 15 := u4x2 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b16)
  have b14 : ¬ v 14 := u4x3 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13)
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b6 : v 6 := u4x0 (d2935 v h) b15 (neg2 b79) (neg2 b53)
  have b57 : ¬ v 57 := u11x0 (d2936 v h) (neg2 b6) b89 b105 b139 b122 (neg2 b5) (neg2 b7) (neg2 b53) b94 (neg2 b91)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b138 : v 138 := u10x1 (d1747 v h) (neg2 b58) (neg2 b4) (neg2 b86) b139 b105 b122 b15 (neg2 b6) (neg2 b53)
  have b27 : ¬ v 27 := u4x3 h.g1.c141 (neg2 b4) (neg2 b6) (neg2 b26)
  exact u3x3 h.g6.c871 (neg2 b138) (neg2 b58) b27

theorem d2938 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 74 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b94 : ¬ v 94 := u4x0 (d2933 v h) b74 b88 (neg2 b91)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b49 : v 49 := u5x0 (d2934 v h) (neg2 b53) b74 b88 (neg2 b91)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b3 : v 3 := u4x2 (d2696 v h) (neg2 b49) (neg2 b52) (neg2 b77)
  have b90 : ¬ v 90 := u7x0 (d2937 v h) (neg2 b3) (neg2 b7) (neg2 b53) b94 (neg2 b77) (neg2 b91)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d2939 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 74 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b94 : ¬ v 94 := u4x0 (d2933 v h) b74 b88 (neg2 b91)
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b53 : ¬ v 53 := u4x0 (d2938 v h) b74 b88 (neg2 b91)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b5 : v 5 := u4x3 (d2032 v h) b49 b88 b75
  have b57 : ¬ v 57 := u5x2 (d2932 v h) b49 (neg2 b54) b88 (neg2 b91)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b79 : ¬ v 79 := u5x4 (d2667 v h) (neg2 b96) (neg2 b2) (neg2 b77) (neg2 b14)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  exact u7x7 (d1469 v h) (neg2 b5) (neg2 b2) b90 (neg2 b58) (neg2 b26) (neg2 b81) (neg2 b14)

theorem d2940 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b53 : ¬ v 53 := u4x0 (d2938 v h) b74 b88 (neg2 b91)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b49 : v 49 := u4x0 (d2939 v h) b74 b88 (neg2 b91)
  have b3 : v 3 := u4x2 (d2696 v h) (neg2 b49) (neg2 b52) (neg2 b77)
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d2941 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b74 : v 74 := u3x0 (d2940 v h) b88 (neg2 b91)
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b57 : ¬ v 57 := u4x3 (d1271 v h) (neg2 b91) (neg2 b74) (neg2 b53)
  have b59 : ¬ v 59 := u4x1 (d1005 v h) (neg2 b53) (neg2 b91) (neg2 b74)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b94 : ¬ v 94 := u2x0 h.g4.c533 b57
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b95 : ¬ v 95 := u4x0 (d1364 v h) (neg2 b4) (neg2 b86) (neg2 b60)
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : v 25 := u3x2 (d2542 v h) (neg2 b81) (neg2 b74)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b6 : ¬ v 6 := u4x1 h.g1.c141 (neg2 b4) (neg2 b26) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g1.c212 (neg2 b13) (neg2 b25) (neg2 b27)
  exact u6x6 (d1858 v h) b6 b15 (neg2 b53) b121 (neg2 b79) (neg2 b52)

theorem d2942 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 115 ∨ v 132 ∨ v 99 ∨ ¬ v 90 ∨ v 98 ∨ ¬ v 54 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b13 : v 13 := u3x0 (d2659 v h) (neg2 b54) (neg2 b79)
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b45 : ¬ v 45 := u5x0 (d2904 v h) (neg2 b74) (neg2 b15) (neg2 b13) (neg2 b54)
  have b84 : ¬ v 84 := u3x1 h.g3.c506 (neg2 b90) b45
  have b133 : ¬ v 133 := u2x0 h.g6.c824 b84
  have b116 : v 116 := u7x3 (d2717 v h) b132 b115 b133 (neg2 b49) b98 b99
  have b83 : v 83 := u2x1 h.g5.c699 (neg2 b116)
  have b39 : v 39 := u3x2 h.g3.c505 (neg2 b90) (neg2 b83)
  have b37 : ¬ v 37 := u4x2 h.g1.c242 (neg2 b13) (neg2 b15) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g1.c246 (neg2 b14) (neg2 b15) (neg2 b39)
  have b61 : ¬ v 61 := u3x1 h.g2.c439 (neg2 b74) b37
  have b62 : ¬ v 62 := u3x1 h.g3.c472 (neg2 b86) b38
  exact u2x2 h.g2.c427 b61 b62

theorem d2943 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b53 : ¬ v 53 := u3x0 (d2941 v h) b88 (neg2 b91)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b98 : ¬ v 98 := u5x0 (d1256 v h) (neg2 b14) (neg2 b54) (neg2 b4) (neg2 b52)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b74 : v 74 := u3x0 (d2940 v h) b88 (neg2 b91)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b59 : ¬ v 59 := u4x0 (d2767 v h) (neg2 b91) (neg2 b94) (neg2 b49)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b89 : ¬ v 89 := u3x0 (d1253 v h) (neg2 b86) (neg2 b60)
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b82 : ¬ v 82 := u3x1 h.g3.c504 (neg2 b90) b33
  have b13 : v 13 := u3x0 (d2659 v h) (neg2 b54) (neg2 b79)
  have b99 : ¬ v 99 := u2x0 h.g4.c574 b82
  have b3 : ¬ v 3 := u4x0 h.g0.c106 (neg2 b4) (neg2 b13) (neg2 b14)
  have b132 : ¬ v 132 := u3x0 h.g6.c818 (neg2 b52) b3
  have b115 : ¬ v 115 := u3x0 h.g5.c693 (neg2 b52) b3
  have b15 : ¬ v 15 := u8x0 (d2942 v h) b115 b132 b99 (neg2 b90) b98 (neg2 b54) (neg2 b74)
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b21 : v 21 := u7x0 (d2221 v h) (neg2 b55) b15 (neg2 b79) b138 b104 b121
  have b27 : v 27 := u7x0 (d2907 v h) b104 b138 b121 b15 (neg2 b79) (neg2 b57)
  exact u4x4 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25) (neg2 b27)

theorem d2944 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 25 ∨ ¬ v 81 ∨ ¬ v 54 ∨ ¬ v 19 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b27 : v 27 := u3x2 h.g3.c503 (neg2 b90) (neg2 b81)
  have b13 : v 13 := u3x0 (d2659 v h) (neg2 b54) (neg2 b79)
  have b21 : ¬ v 21 := u4x1 h.g1.c272 (neg2 b19) (neg2 b25) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g1.c212 (neg2 b13) (neg2 b25) (neg2 b27)
  have b103 : ¬ v 103 := u3x0 h.g5.c612 (neg2 b55) b21
  have b120 : ¬ v 120 := u3x0 h.g5.c737 (neg2 b55) b21
  have b137 : ¬ v 137 := u3x0 h.g6.c862 (neg2 b55) b21
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  exact u8x8 (d1082 v h) (neg2 b79) b121 b138 b104 b120 b103 b15 b137

theorem d2945 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b74 : v 74 := u3x0 (d2940 v h) b88 (neg2 b91)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b53 : ¬ v 53 := u3x0 (d2941 v h) b88 (neg2 b91)
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b94 : ¬ v 94 := u3x0 (d2943 v h) b88 (neg2 b91)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : v 25 := u3x2 (d2542 v h) (neg2 b81) (neg2 b74)
  have b90 : ¬ v 90 := u6x0 (d2944 v h) (neg2 b25) (neg2 b81) (neg2 b54) (neg2 b19) (neg2 b55)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b135 : v 135 := u6x4 (d1659 v h) (neg2 b89) (neg2 b4) (neg2 b81) (neg2 b86) (neg2 b52)
  have b64 : ¬ v 64 := u5x0 (d1649 v h) (neg2 b6) (neg2 b89) (neg2 b86) (neg2 b4)
  exact u2x2 h.g6.c841 (neg2 b135) b64

theorem d2948 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 76 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b88 : v 88 := u2x0 (d2945 v h) (neg2 b91)
  have b94 : ¬ v 94 := u3x0 (d2919 v h) (neg2 b88) (neg2 b91)
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b13 : v 13 := u4x0 (d2923 v h) (neg2 b50) (neg2 b77) (neg2 b53)
  have b95 : ¬ v 95 := u5x0 (d2149 v h) (neg2 b52) (neg2 b4) (neg2 b50) (neg2 b2)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b5 : v 5 := u6x0 (d1616 v h) b75 b137 b103 b120 (neg2 b88)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  exact u7x7 (d2375 v h) (neg2 b81) b27 b121 b104 b138 b15 (neg2 b53)

theorem d2949 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b88 : v 88 := u2x0 (d2945 v h) (neg2 b91)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b50 : ¬ v 50 := u3x0 (d2948 v h) (neg2 b76) (neg2 b91)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b7 : v 7 := u3x2 h.g3.c509 (neg2 b91) (neg2 b49)
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b34 : v 34 := u3x2 h.g3.c513 (neg2 b91) (neg2 b59)
  exact u4x4 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b33) (neg2 b34)

theorem d2950 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected z)
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b55 : v 55 := u2x1 h.g3.c508 (neg2 b91)
  have b4 : v 4 := u2x0 (d2930 v h) (neg2 b91)
  have b88 : v 88 := u2x0 (d2945 v h) (neg2 b91)
  have b53 : v 53 := u2x1 h.g3.c483 (neg2 b88)
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b94 : ¬ v 94 := u3x0 (d2919 v h) (neg2 b88) (neg2 b91)
  have b74 : v 74 := u2x0 (d2949 v h) (neg2 b91)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b57 : ¬ v 57 := u4x3 (d1271 v h) (neg2 b91) (neg2 b74) (neg2 b53)
  have b59 : ¬ v 59 := u4x1 (d1005 v h) (neg2 b53) (neg2 b91) (neg2 b74)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b33 : ¬ v 33 := u3x0 (d1361 v h) (neg2 b86) (neg2 b60)
  have b95 : ¬ v 95 := u4x0 (d1364 v h) (neg2 b4) (neg2 b86) (neg2 b60)
  have b121 : ¬ v 121 := u3x0 h.g5.c747 (neg2 b60) b33
  have b138 : ¬ v 138 := u3x0 h.g6.c872 (neg2 b60) b33
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : v 25 := u3x2 (d2542 v h) (neg2 b81) (neg2 b74)
  have b27 : ¬ v 27 := u4x3 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25)
  have b104 : ¬ v 104 := u3x0 h.g5.c621 (neg2 b58) b27
  exact u7x7 (d2375 v h) (neg2 b81) b27 b121 b104 b138 b15 (neg2 b53)

theorem d2951 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 17 ∨ ¬ v 94 ∨ ¬ v 13 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  exact u4x4 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b19) (neg2 b23)

theorem d2952 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 5 ∨ ¬ v 53 ∨ ¬ v 2 ∨ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b89 : ¬ v 89 := u3x0 h.g3.c494 (neg2 b56) b21
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b14 : v 14 := u4x0 (d1298 v h) b4 (neg2 b79) (neg2 b86)
  have b15 : v 15 := u5x1 (d2664 v h) b21 (neg2 b53) (neg2 b56) (neg2 b79)
  exact u4x4 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14) (neg2 b15)

theorem d2953 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 53 ∨ ¬ v 2 ∨ v 4 ∨ ¬ v 76 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b5 : v 5 := u4x3 (d2032 v h) b49 b88 b75
  have b56 : ¬ v 56 := u6x0 (d2952 v h) (neg2 b5) (neg2 b53) (neg2 b2) b4 b88
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b14 : ¬ v 14 := u7x5 (d1516 v h) (neg2 b76) (neg2 b20) (neg2 b2) (neg2 b80) (neg2 b50) (neg2 b53)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b89 : v 89 := u4x3 (d1319 v h) b21 (neg2 b55) (neg2 b80)
  exact u2x2 h.g3.c491 (neg2 b89) b54

theorem d2954 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b79 : ¬ v 79 := u4x2 (d1298 v h) b14 b4 (neg2 b86)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d2955 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 49 ∨ ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  exact u4x4 h.g0.c23 (neg2 b2) (neg2 b9) (neg2 b14) (neg2 b17)

theorem d2956 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 94 ∨ ¬ v 53 ∨ ¬ v 14 ∨ v 4 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b15 : ¬ v 15 := u6x3 (d1605 v h) (neg2 b77) (neg2 b90) (neg2 b14) b4 (neg2 b86)
  have b13 : v 13 := u4x0 (d1697 v h) (neg2 b79) (neg2 b53) b75
  have b96 : ¬ v 96 := u5x0 (d2667 v h) (neg2 b2) (neg2 b77) (neg2 b14) (neg2 b79)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : ¬ v 58 := u11x1 (d2920 v h) b74 (neg2 b5) b137 b103 b120 (neg2 b13) b15 (neg2 b79) b94 b4
  exact u2x2 h.g4.c541 (neg2 b95) b58

theorem d2957 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 4 ∨ v 74 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b14 : v 14 := u3x0 (d2954 v h) b4 b88
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b49 : v 49 := u6x0 (d2953 v h) (neg2 b53) (neg2 b2) b4 (neg2 b76) b88
  have b3 : v 3 := u4x2 (d2696 v h) (neg2 b49) (neg2 b52) (neg2 b77)
  have b94 : ¬ v 94 := u5x0 (d2955 v h) (neg2 b49) (neg2 b53) (neg2 b14) (neg2 b2)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b90 : ¬ v 90 := u6x0 (d2956 v h) b94 (neg2 b53) (neg2 b14) b4 b74
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b5 : ¬ v 5 := u6x5 (d2539 v h) (neg2 b2) (neg2 b26) (neg2 b14) b94 (neg2 b89)
  exact u6x6 (d2481 v h) (neg2 b77) (neg2 b54) (neg2 b6) (neg2 b3) (neg2 b49) b5

theorem d2958 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 54 ∨ ¬ v 2 ∨ v 4 ∨ ¬ v 76 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b14 : v 14 := u3x0 (d2954 v h) b4 b88
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b5 : v 5 := u4x3 (d2032 v h) b49 b88 b75
  have b98 : ¬ v 98 := u2x0 (d2686 v h) (neg2 b50)
  have b115 : ¬ v 115 := u2x0 (d2687 v h) (neg2 b50)
  have b132 : ¬ v 132 := u2x0 (d2688 v h) (neg2 b50)
  have b92 : ¬ v 92 := u5x0 (d1150 v h) (neg2 b2) (neg2 b50) (neg2 b14) (neg2 b54)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b90 : ¬ v 90 := u9x0 (d1777 v h) (neg2 b86) (neg2 b77) (neg2 b20) b98 (neg2 b19) b132 (neg2 b80) b115
  have b89 : ¬ v 89 := u6x2 (d2546 v h) (neg2 b2) (neg2 b14) (neg2 b20) b91 (neg2 b5)
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d2959 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 94 ∨ ¬ v 49 ∨ ¬ v 54 ∨ ¬ v 14 ∨ v 4 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b17 : ¬ v 17 := u4x3 h.g0.c23 (neg2 b2) (neg2 b9) (neg2 b14)
  have b95 : ¬ v 95 := u3x0 h.g4.c544 (neg2 b54) b17
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b15 : ¬ v 15 := u6x3 (d1605 v h) (neg2 b77) (neg2 b90) (neg2 b14) b4 (neg2 b86)
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b27 : v 27 := u7x0 (d2907 v h) b104 b138 b121 b15 (neg2 b79) (neg2 b57)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b26 : ¬ v 26 := u4x2 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b27)
  have b33 : ¬ v 33 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b35)
  have b100 : ¬ v 100 := u3x0 h.g4.c588 (neg2 b57) b26
  have b134 : ¬ v 134 := u3x0 h.g6.c838 (neg2 b57) b26
  have b117 : ¬ v 117 := u3x0 h.g5.c713 (neg2 b57) b26
  exact u12x12 (d1381 v h) (neg2 b90) (neg2 b9) (neg2 b94) b95 b134 b117 b100 (neg2 b2) b4 (neg2 b5) b33 (neg2 b86)

theorem d2960 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 4 ∨ v 74 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b53 : ¬ v 53 := u4x0 (d2957 v h) b4 b74 b88
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b49 : v 49 := u6x0 (d2958 v h) (neg2 b54) (neg2 b2) b4 (neg2 b76) b88
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  have b3 : v 3 := u4x2 (d2696 v h) (neg2 b49) (neg2 b52) (neg2 b77)
  have b14 : v 14 := u3x0 (d2954 v h) b4 b88
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b90 : ¬ v 90 := u7x0 (d2959 v h) (neg2 b94) (neg2 b49) (neg2 b54) (neg2 b14) b4 b74
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b15 : ¬ v 15 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b13)
  have b5 : v 5 := u6x5 (d2481 v h) (neg2 b77) (neg2 b54) (neg2 b6) (neg2 b3) (neg2 b49)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b20 : ¬ v 20 := u6x3 (d2546 v h) (neg2 b2) (neg2 b14) (neg2 b89) b91 (neg2 b5)
  have b21 : v 21 := u6x0 (d1869 v h) b121 b91 b104 (neg2 b89) b138
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  have b23 : ¬ v 23 := u4x3 h.g0.c41 (neg2 b5) (neg2 b9) (neg2 b21)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  exact u3x3 h.g4.c537 (neg2 b94) (neg2 b55) b23

theorem d2961 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 74 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b14 : v 14 := u3x0 (d2954 v h) b4 b88
  have b53 : ¬ v 53 := u4x0 (d2957 v h) b4 b74 b88
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b49 : v 49 := u6x0 (d2958 v h) (neg2 b54) (neg2 b2) b4 (neg2 b76) b88
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  have b94 : ¬ v 94 := u4x0 (d2960 v h) b4 b74 b88
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b81 : ¬ v 81 := u3x1 h.g3.c453 (neg2 b76) b25
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b17 : v 17 := u3x2 h.g4.c544 (neg2 b95) (neg2 b54)
  exact u7x7 (d2912 v h) b74 (neg2 b58) b25 (neg2 b17) b94 (neg2 b14) b4

theorem d2962 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 50 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b8 : v 8 := u3x2 h.g3.c518 (neg2 b92) (neg2 b52)
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  exact u4x4 h.g0.c7 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d2963 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 74 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b4 : v 4 := u3x0 (d2961 v h) b74 b88
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b116 : ¬ v 116 := u2x0 (d2690 v h) (neg2 b77)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b5 : v 5 := u4x3 (d2032 v h) b49 b88 b75
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b6 : ¬ v 6 := u4x3 h.g0.c6 (neg2 b2) (neg2 b5) (neg2 b4)
  have b89 : ¬ v 89 := u3x0 h.g3.c493 (neg2 b52) b6
  have b104 : ¬ v 104 := u3x0 h.g5.c618 (neg2 b52) b6
  have b138 : ¬ v 138 := u3x0 h.g6.c868 (neg2 b52) b6
  have b121 : ¬ v 121 := u3x0 h.g5.c743 (neg2 b52) b6
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b92 : ¬ v 92 := u3x0 (d2962 v h) (neg2 b50) (neg2 b4)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b55 : v 55 := u6x0 (d2166 v h) (neg2 b90) (neg2 b86) (neg2 b5) b92 (neg2 b2)
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  have b19 : v 19 := u4x0 (d2534 v h) (neg2 b50) (neg2 b55) b75
  have b21 : v 21 := u4x0 (d1319 v h) (neg2 b55) (neg2 b80) b89
  have b14 : ¬ v 14 := u4x2 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b16)
  have b53 : ¬ v 53 := u9x8 (d2699 v h) b104 b121 b138 (neg2 b21) b116 (neg2 b50) (neg2 b79) (neg2 b19)
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  exact u2x2 h.g2.c423 b53 b54

theorem d2964 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 89 ∨ ¬ v 5 ∨ ¬ v 79 ∨ ¬ v 9 ∨ ¬ v 94 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b15 : ¬ v 15 := u4x2 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b17)
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b80 : ¬ v 80 := u6x1 (d1371 v h) (neg2 b55) (neg2 b9) (neg2 b94) (neg2 b5) b89
  have b21 : ¬ v 21 := u4x2 h.g0.c41 (neg2 b5) (neg2 b9) (neg2 b23)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b56 : ¬ v 56 := u5x3 (d2664 v h) b21 b15 (neg2 b53) (neg2 b79)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  exact u2x2 h.g3.c516 (neg2 b92) b56

theorem d2966 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 53 ∨ ¬ v 3 ∨ v 97 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b97 : ¬ v 97 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b13 : v 13 := u5x0 (d2449 v h) (neg2 b54) (neg2 b53) b97 b75
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d2967 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 98 ∨ ¬ v 49 ∨ ¬ v 4 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  exact u7x7 (d2694 v h) (neg2 b52) (neg2 b49) (neg2 b4) b98 (neg2 b56) (neg2 b77) (neg2 b20)

theorem d2968 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 74 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b49 : v 49 := u3x0 (d2963 v h) b74 b88
  have b3 : v 3 := u4x2 (d2696 v h) (neg2 b49) (neg2 b52) (neg2 b77)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b4 : v 4 := u3x0 (d2961 v h) b74 b88
  have b54 : ¬ v 54 := u5x0 (d2966 v h) (neg2 b53) (neg2 b3) b97 (neg2 b4)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u3x2 h.g3.c500 (neg2 b90) (neg2 b77)
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b56 : ¬ v 56 := u5x0 (d2967 v h) b98 (neg2 b49) (neg2 b4) (neg2 b77)
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b7 : v 7 := u3x2 h.g3.c525 (neg2 b93) (neg2 b77)
  have b16 : v 16 := u3x2 h.g3.c527 (neg2 b93) (neg2 b79)
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b15 : ¬ v 15 := u4x2 h.g0.c25 (neg2 b5) (neg2 b7) (neg2 b16)
  have b6 : ¬ v 6 := u4x1 h.g0.c122 (neg2 b3) (neg2 b19) (neg2 b21)
  exact u4x4 (d2935 v h) b6 b15 (neg2 b79) (neg2 b53)

theorem d2969 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr z)
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b4 : v 4 := u3x0 (d2961 v h) b74 b88
  have b49 : v 49 := u3x0 (d2963 v h) b74 b88
  have b3 : v 3 := u4x2 (d2696 v h) (neg2 b49) (neg2 b52) (neg2 b77)
  have b53 : ¬ v 53 := u3x0 (d2968 v h) b74 b88
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b13 : v 13 := u4x0 (d2462 v h) (neg2 b77) (neg2 b54) (neg2 b49)
  exact u4x4 h.g0.c106 (neg2 b3) (neg2 b4) (neg2 b13) (neg2 b14)

theorem d2970 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 17 ∨ ¬ v 94 ∨ ¬ v 13 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u3x2 h.g4.c537 (neg2 b94) (neg2 b55)
  have b19 : v 19 := u3x2 h.g2.c436 (neg2 b74) (neg2 b55)
  exact u4x4 h.g1.c199 (neg2 b13) (neg2 b17) (neg2 b19) (neg2 b23)

theorem d2971 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 5 ∨ v 76 ∨ ¬ v 90 ∨ ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b55 : ¬ v 55 := u5x0 (d2970 v h) (neg2 b17) (neg2 b94) (neg2 b13) (neg2 b74)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b63 : ¬ v 63 := u4x2 (d1874 v h) b76 (neg2 b86) (neg2 b20)
  have b80 : ¬ v 80 := u10x2 (d2451 v h) (neg2 b90) (neg2 b20) (neg2 b14) (neg2 b53) b131 b97 b114 b75 b5
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b60 : ¬ v 60 := u5x0 (d1444 v h) (neg2 b86) (neg2 b46) (neg2 b92) (neg2 b44)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u4x4 h.g1.c229 (neg2 b13) (neg2 b17) (neg2 b31) (neg2 b35)

theorem d2972 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 76 ∨ ¬ v 90 ∨ ¬ v 53 ∨ ¬ v 14 ∨ v 4 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b94 : ¬ v 94 := u7x0 (d2971 v h) b5 b76 (neg2 b90) (neg2 b53) (neg2 b14) (neg2 b74)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b57 : ¬ v 57 := u6x4 (d2616 v h) b76 (neg2 b14) (neg2 b79) (neg2 b26) b75
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  exact u10x10 (d2451 v h) (neg2 b90) (neg2 b20) (neg2 b80) (neg2 b14) (neg2 b53) b131 b97 b114 b75 b5

theorem d2973 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 89 ∨ ¬ v 5 ∨ v 76 ∨ ¬ v 79 ∨ ¬ v 53 ∨ ¬ v 14 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b55 : ¬ v 55 := u7x0 (d2964 v h) b89 (neg2 b5) (neg2 b79) (neg2 b9) (neg2 b94) (neg2 b53)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b63 : ¬ v 63 := u4x2 (d1874 v h) b76 (neg2 b86) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b80 : ¬ v 80 := u4x2 (d2849 v h) b19 (neg2 b56) b75
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b60 : ¬ v 60 := u5x0 (d1444 v h) (neg2 b86) (neg2 b46) (neg2 b92) (neg2 b44)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u4x4 h.g1.c229 (neg2 b13) (neg2 b17) (neg2 b31) (neg2 b35)

theorem d2974 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 13 ∨ ¬ v 14 ∨ v 4 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  exact u4x4 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19) (neg2 b20)

theorem d2975 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 53 ∨ ¬ v 14 ∨ v 4 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b80 : ¬ v 80 := u5x0 (d2974 v h) (neg2 b13) (neg2 b14) b4 (neg2 b49)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b26 : ¬ v 26 := u4x3 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b25)
  have b94 : v 94 := u4x1 (d2059 v h) (neg2 b86) b26 b4
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b19 : ¬ v 19 := u4x2 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b20)
  have b77 : ¬ v 77 := u3x0 (d2738 v h) (neg2 b74) b19
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b63 : ¬ v 63 := u4x3 (d1885 v h) (neg2 b74) (neg2 b86) (neg2 b20)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b89 : ¬ v 89 := u4x2 (d2268 v h) (neg2 b64) (neg2 b52) (neg2 b92)
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b5 : v 5 := u7x0 (d2972 v h) b76 (neg2 b90) (neg2 b53) (neg2 b14) b4 (neg2 b74)
  exact u8x8 (d2973 v h) (neg2 b94) b89 (neg2 b5) b76 (neg2 b79) (neg2 b53) (neg2 b14) (neg2 b74)

theorem d2976 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b14 : v 14 := u3x0 (d2954 v h) b4 b88
  have b74 : v 74 := u2x0 (d2969 v h) b88
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b80 : ¬ v 80 := u5x0 (d2974 v h) (neg2 b13) (neg2 b14) b4 (neg2 b49)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b63 : ¬ v 63 := u4x3 (d1885 v h) (neg2 b74) (neg2 b86) (neg2 b20)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b89 : ¬ v 89 := u4x2 (d2268 v h) (neg2 b64) (neg2 b52) (neg2 b92)
  have b90 : ¬ v 90 := u5x0 (d2975 v h) (neg2 b53) (neg2 b14) b4 (neg2 b74)
  exact u3x3 h.g3.c482 b88 b89 b90

theorem d2977 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 54 ∨ ¬ v 14 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b16 : v 16 := u3x2 h.g3.c519 (neg2 b92) (neg2 b54)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b63 : ¬ v 63 := u4x3 (d1885 v h) (neg2 b74) (neg2 b86) (neg2 b20)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u4x4 h.g1.c262 (neg2 b14) (neg2 b16) (neg2 b44) (neg2 b46)

theorem d2978 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr z)
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b74 : v 74 := u2x0 (d2969 v h) b88
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b14 : v 14 := u3x0 (d2954 v h) b4 b88
  have b53 : ¬ v 53 := u3x0 (d2976 v h) b4 b88
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b92 : ¬ v 92 := u4x0 (d2977 v h) (neg2 b54) (neg2 b14) (neg2 b74)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b13 : ¬ v 13 := u5x1 (d2974 v h) (neg2 b80) (neg2 b14) b4 (neg2 b49)
  have b63 : ¬ v 63 := u4x3 (d1885 v h) (neg2 b74) (neg2 b86) (neg2 b20)
  have b79 : ¬ v 79 := u3x2 (d2659 v h) b13 (neg2 b54)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b45 : v 45 := u3x2 h.g3.c498 (neg2 b89) (neg2 b64)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b15 : ¬ v 15 := u4x1 h.g1.c261 (neg2 b14) (neg2 b44) (neg2 b45)
  have b21 : ¬ v 21 := u4x1 h.g2.c321 (neg2 b20) (neg2 b44) (neg2 b45)
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  exact u6x6 (d1869 v h) b21 b121 b91 b104 (neg2 b89) b138

theorem d2979 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 90 ∨ v 76 ∨ ¬ v 14 ∨ ¬ v 53 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b5 : v 5 := u7x1 (d2971 v h) (neg2 b94) b76 (neg2 b90) (neg2 b53) (neg2 b14) (neg2 b74)
  have b15 : ¬ v 15 := u4x2 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b17)
  have b89 : v 89 := u8x1 (d2973 v h) (neg2 b94) (neg2 b5) b76 (neg2 b79) (neg2 b53) (neg2 b14) (neg2 b74)
  have b120 : ¬ v 120 := u3x0 h.g5.c736 (neg2 b53) b15
  have b103 : ¬ v 103 := u3x0 h.g4.c611 (neg2 b53) b15
  have b137 : ¬ v 137 := u3x0 h.g6.c861 (neg2 b53) b15
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b54 : v 54 := u2x1 h.g3.c491 (neg2 b89)
  exact u8x8 (d1123 v h) b15 b139 b122 b120 b105 b103 b137 (neg2 b54)

theorem d2980 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 94 ∨ ¬ v 90 ∨ ¬ v 53 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b74 : v 74 := u2x0 (d2969 v h) b88
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b4 : v 4 := u2x0 (d2978 v h) b88
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b138 : ¬ v 138 := u5x0 (d1766 v h) (neg2 b80) (neg2 b86) (neg2 b53) (neg2 b90)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b96 : ¬ v 96 := u7x0 (d1771 v h) b75 b138 (neg2 b4) (neg2 b80) (neg2 b86) (neg2 b90)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b122 : ¬ v 122 := u3x0 h.g6.c752 (neg2 b79) b15
  have b139 : ¬ v 139 := u3x0 h.g6.c877 (neg2 b79) b15
  have b105 : ¬ v 105 := u3x0 h.g5.c627 (neg2 b79) b15
  have b6 : v 6 := u4x0 (d2935 v h) b15 (neg2 b79) (neg2 b53)
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  exact u10x10 (d1747 v h) (neg2 b58) b138 (neg2 b4) (neg2 b86) b139 b105 b122 b15 (neg2 b6) (neg2 b53)

theorem d2981 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr z)
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b4 : v 4 := u2x0 (d2978 v h) b88
  have b74 : v 74 := u2x0 (d2969 v h) b88
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b63 : ¬ v 63 := u4x3 (d1885 v h) (neg2 b74) (neg2 b86) (neg2 b20)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  exact u5x5 (d1269 v h) (neg2 b92) (neg2 b44) (neg2 b64) (neg2 b4) (neg2 b52)

theorem d2982 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 14 ∨ ¬ v 53 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b74 : v 74 := u2x0 (d2969 v h) b88
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b4 : v 4 := u2x0 (d2978 v h) b88
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b3 : ¬ v 3 := u4x0 h.g0.c106 (neg2 b4) (neg2 b13) (neg2 b14)
  have b77 : ¬ v 77 := u4x3 (d2696 v h) (neg2 b49) (neg2 b52) b3
  have b76 : ¬ v 76 := u2x0 h.g3.c449 b77
  have b92 : ¬ v 92 := u2x0 (d2981 v h) b88
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b94 : ¬ v 94 := u6x0 (d2979 v h) (neg2 b90) b76 (neg2 b14) (neg2 b53) (neg2 b74)
  exact u5x5 (d2980 v h) (neg2 b80) b94 (neg2 b90) (neg2 b53) b88

theorem d2983 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 53 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b74 : v 74 := u2x0 (d2969 v h) b88
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b92 : ¬ v 92 := u2x0 (d2981 v h) b88
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b4 : v 4 := u2x0 (d2978 v h) b88
  have b119 : ¬ v 119 := u6x0 (d2727 v h) (neg2 b74) (neg2 b13) b97 (neg2 b14) (neg2 b80)
  have b20 : ¬ v 20 := u4x3 h.g1.c196 (neg2 b13) (neg2 b14) (neg2 b19)
  have b56 : ¬ v 56 := u3x1 h.g3.c469 (neg2 b86) b20
  have b136 : ¬ v 136 := u3x0 h.g6.c853 (neg2 b80) b20
  have b102 : ¬ v 102 := u3x0 h.g4.c603 (neg2 b80) b20
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b134 : ¬ v 134 := u3x0 h.g6.c837 (neg2 b55) b20
  have b117 : ¬ v 117 := u3x0 h.g5.c712 (neg2 b55) b20
  have b100 : ¬ v 100 := u3x0 h.g4.c587 (neg2 b55) b20
  have b90 : ¬ v 90 := u4x0 (d2982 v h) (neg2 b14) (neg2 b53) b88
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b64 : ¬ v 64 := u5x0 (d1649 v h) (neg2 b6) (neg2 b89) (neg2 b86) (neg2 b4)
  have b70 : v 70 := u8x1 (d1233 v h) (neg2 b89) b100 b117 b119 b102 (neg2 b4) (neg2 b86)
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  exact u4x4 h.g6.c832 (neg2 b70) b134 b135 b136

theorem d2984 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr z)
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b74 : v 74 := u2x0 (d2969 v h) b88
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b92 : ¬ v 92 := u2x0 (d2981 v h) b88
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b4 : v 4 := u2x0 (d2978 v h) b88
  have b13 : v 13 := u3x2 h.g2.c435 (neg2 b74) (neg2 b53)
  have b14 : ¬ v 14 := u3x0 (d2983 v h) (neg2 b53) b88
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b90 : v 90 := u3x2 h.g3.c482 b88 b89
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b94 : v 94 := u5x1 (d2980 v h) (neg2 b80) (neg2 b90) (neg2 b53) b88
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b6 : v 6 := u4x0 (d2935 v h) b15 (neg2 b79) (neg2 b53)
  have b55 : ¬ v 55 := u5x0 (d2970 v h) (neg2 b17) (neg2 b94) (neg2 b13) (neg2 b74)
  have b20 : ¬ v 20 := u4x2 h.g0.c126 (neg2 b4) (neg2 b6) (neg2 b21)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  exact u3x3 h.g3.c469 (neg2 b86) (neg2 b56) b20

theorem d2985 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr z)
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b4 : v 4 := u2x0 (d2978 v h) b88
  have b53 : ¬ v 53 := u2x0 (d2984 v h) b88
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b74 : v 74 := u2x0 (d2969 v h) b88
  have b49 : v 49 := u2x1 h.g2.c433 (neg2 b74)
  have b114 : ¬ v 114 := u2x0 (d2724 v h) (neg2 b49)
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b131 : ¬ v 131 := u2x0 (d2715 v h) (neg2 b49)
  have b92 : ¬ v 92 := u2x0 (d2981 v h) b88
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b79 : v 79 := u2x1 h.g3.c499 (neg2 b90)
  have b21 : v 21 := u3x2 h.g3.c502 (neg2 b90) (neg2 b80)
  have b13 : v 13 := u3x0 (d2659 v h) (neg2 b54) (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  have b104 : ¬ v 104 := u3x0 h.g5.c619 (neg2 b54) b15
  have b121 : ¬ v 121 := u3x0 h.g5.c744 (neg2 b54) b15
  have b138 : ¬ v 138 := u3x0 h.g6.c869 (neg2 b54) b15
  have b96 : ¬ v 96 := u7x0 (d1771 v h) b75 b138 (neg2 b4) (neg2 b80) (neg2 b86) (neg2 b90)
  have b94 : v 94 := u3x0 h.g4.c532 b95 b96
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b27 : v 27 := u7x0 (d2907 v h) b104 b138 b121 b15 (neg2 b79) (neg2 b57)
  exact u4x4 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25) (neg2 b27)

theorem d2986 (v : Nat → Prop) (h : Inputs v) : v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected z
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b74 : v 74 := u2x0 (d2969 v h) b88
  have b4 : v 4 := u2x0 (d2978 v h) b88
  have b53 : ¬ v 53 := u2x0 (d2984 v h) b88
  have b54 : v 54 := u2x1 h.g2.c423 b53
  have b14 : v 14 := u3x2 h.g3.c468 (neg2 b86) (neg2 b54)
  have b95 : ¬ v 95 := u5x0 (d1229 v h) (neg2 b4) (neg2 b14) (neg2 b52) (neg2 b54)
  have b90 : ¬ v 90 := u2x0 (d2985 v h) b88
  have b89 : v 89 := u3x1 h.g3.c482 b88 b90
  have b60 : ¬ v 60 := u3x2 (d1253 v h) (neg2 b89) (neg2 b86)
  have b6 : v 6 := u3x2 h.g3.c493 (neg2 b89) (neg2 b52)
  have b64 : ¬ v 64 := u5x0 (d1649 v h) (neg2 b6) (neg2 b89) (neg2 b86) (neg2 b4)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b135 : ¬ v 135 := u2x0 h.g6.c841 b64
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  have b43 : v 43 := u3x2 h.g2.c440 (neg2 b74) (neg2 b63)
  have b81 : ¬ v 81 := u6x2 (d1659 v h) (neg2 b89) (neg2 b4) (neg2 b86) b135 (neg2 b52)
  have b94 : ¬ v 94 := u5x0 (d1847 v h) (neg2 b31) (neg2 b59) (neg2 b43) (neg2 b63)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d2987 (v : Nat → Prop) (h : Inputs v) : v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected z
  have b88 : v 88 := u1x0 (d2986 v h) 
  exact u2x2 h.g3.c483 (neg2 b88) b53

theorem d2989 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 14 ∨ ¬ v 2 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u1x0 (d2987 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b49 : ¬ v 49 := u5x1 (d2955 v h) (neg2 b94) (neg2 b53) (neg2 b14) (neg2 b2)
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b13 : v 13 := u4x0 (d2923 v h) (neg2 b50) (neg2 b77) (neg2 b53)
  have b55 : ¬ v 55 := u5x0 (d2951 v h) (neg2 b17) (neg2 b94) (neg2 b13) (neg2 b50)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b80 : ¬ v 80 := u7x3 (d1516 v h) (neg2 b76) (neg2 b20) (neg2 b2) (neg2 b50) (neg2 b14) (neg2 b53)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b64 : ¬ v 64 := u5x0 (d2201 v h) (neg2 b7) (neg2 b86) (neg2 b92) (neg2 b2)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b61 : ¬ v 61 := u4x2 (d1812 v h) (neg2 b88) (neg2 b94) (neg2 b63)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  exact u4x4 h.g0.c82 (neg2 b2) (neg2 b7) (neg2 b38) (neg2 b40)

theorem d2990 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 14 ∨ v 4 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b53 : v 53 := u1x0 (d2987 v h) 
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b94 : ¬ v 94 := u4x0 (d2989 v h) (neg2 b14) (neg2 b2) (neg2 b76)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b15 : ¬ v 15 := u4x3 h.g0.c21 (neg2 b2) (neg2 b5) (neg2 b14)
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b104 : ¬ v 104 := u2x0 h.g5.c616 b60
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b138 : ¬ v 138 := u3x0 h.g6.c871 (neg2 b58) b27
  have b121 : ¬ v 121 := u3x0 h.g5.c746 (neg2 b58) b27
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : ¬ v 80 := u10x0 (d1915 v h) b15 (neg2 b86) (neg2 b53) b104 b121 b138 (neg2 b5) b4 (neg2 b2)
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d2991 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 4 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b53 : v 53 := u1x0 (d2987 v h) 
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b94 : ¬ v 94 := u4x0 (d2989 v h) (neg2 b14) (neg2 b2) (neg2 b76)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b49 : ¬ v 49 := u4x0 (d2990 v h) (neg2 b14) b4 b74
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b98 : ¬ v 98 := u2x0 (d2686 v h) (neg2 b50)
  have b115 : ¬ v 115 := u2x0 (d2687 v h) (neg2 b50)
  have b132 : ¬ v 132 := u2x0 (d2688 v h) (neg2 b50)
  have b13 : v 13 := u4x0 (d2923 v h) (neg2 b50) (neg2 b77) (neg2 b53)
  have b25 : ¬ v 25 := u4x2 h.g1.c211 (neg2 b13) (neg2 b14) (neg2 b26)
  have b57 : ¬ v 57 := u6x4 (d2669 v h) b25 b115 b132 b98 b75
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  exact u7x7 (d1516 v h) (neg2 b76) (neg2 b20) (neg2 b2) (neg2 b80) (neg2 b50) (neg2 b14) (neg2 b53)

theorem d2992 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 59 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b35 : v 35 := u3x2 h.g4.c538 (neg2 b94) (neg2 b59)
  exact u5x5 (d1494 v h) (neg2 b49) (neg2 b35) (neg2 b94) (neg2 b33) (neg2 b88)

theorem d2993 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 4 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b94 : ¬ v 94 := u3x0 (d2992 v h) (neg2 b59) (neg2 b49)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  have b115 : ¬ v 115 := u3x0 h.g5.c696 (neg2 b58) b25
  exact u5x5 (d2683 v h) b132 b115 (neg2 b77) (neg2 b49) b98

theorem d2994 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 13 ∨ ¬ v 50 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u1x0 (d2987 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b132 : ¬ v 132 := u2x0 (d2688 v h) (neg2 b50)
  have b115 : ¬ v 115 := u2x0 (d2687 v h) (neg2 b50)
  have b98 : ¬ v 98 := u2x0 (d2686 v h) (neg2 b50)
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b25 : v 25 := u6x0 (d2669 v h) b115 b132 b98 (neg2 b57) b75
  have b55 : ¬ v 55 := u5x0 (d2951 v h) (neg2 b17) (neg2 b94) (neg2 b13) (neg2 b50)
  have b15 : ¬ v 15 := u4x1 h.g1.c212 (neg2 b13) (neg2 b25) (neg2 b27)
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b21 : ¬ v 21 := u7x5 (d1493 v h) (neg2 b50) b75 (neg2 b20) (neg2 b86) b15 (neg2 b88)
  have b80 : ¬ v 80 := u4x1 (d2804 v h) b21 b15 (neg2 b88)
  have b93 : ¬ v 93 := u2x0 h.g3.c524 b80
  have b92 : v 92 := u3x1 h.g3.c507 b91 b93
  have b7 : v 7 := u3x2 h.g3.c517 (neg2 b92) (neg2 b50)
  have b64 : ¬ v 64 := u5x0 (d2201 v h) (neg2 b7) (neg2 b86) (neg2 b92) (neg2 b2)
  have b63 : v 63 := u2x0 h.g2.c428 b64
  have b61 : ¬ v 61 := u4x2 (d1812 v h) (neg2 b88) (neg2 b94) (neg2 b63)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b40 : v 40 := u3x2 h.g3.c522 (neg2 b92) (neg2 b62)
  exact u4x4 h.g0.c82 (neg2 b2) (neg2 b7) (neg2 b38) (neg2 b40)

theorem d2995 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 26 ∨ ¬ v 13 ∨ v 132 ∨ v 115 ∨ v 98 ∨ v 90 ∨ v 54 ∨ v 4 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b25 : v 25 := u6x0 (d2669 v h) b115 b132 b98 (neg2 b57) b75
  have b15 : v 15 := u8x3 (d1611 v h) (neg2 b77) (neg2 b27) b90 b54 b4 (neg2 b26) (neg2 b86)
  exact u4x4 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25) (neg2 b27)

theorem d2996 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr z)
  have b53 : v 53 := u1x0 (d2987 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b2 : v 2 := u4x0 (d1806 v h) b74 (neg2 b86) b4
  have b14 : ¬ v 14 := u3x0 (d2991 v h) b4 b74
  have b54 : ¬ v 54 := u3x1 h.g3.c468 (neg2 b86) b14
  have b79 : ¬ v 79 := u4x2 (d1298 v h) b14 b4 (neg2 b86)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b90 : ¬ v 90 := u2x0 h.g3.c499 b79
  have b49 : ¬ v 49 := u3x0 (d2993 v h) b4 b74
  have b50 : v 50 := u2x1 h.g2.c421 b49
  have b98 : ¬ v 98 := u2x0 (d2686 v h) (neg2 b50)
  have b115 : ¬ v 115 := u2x0 (d2687 v h) (neg2 b50)
  have b132 : ¬ v 132 := u2x0 (d2688 v h) (neg2 b50)
  have b13 : v 13 := u4x0 (d2923 v h) (neg2 b50) (neg2 b77) (neg2 b53)
  have b94 : ¬ v 94 := u4x0 (d2994 v h) (neg2 b13) (neg2 b50) (neg2 b2)
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b57 : ¬ v 57 := u10x0 (d2995 v h) (neg2 b26) (neg2 b13) b132 b115 b98 b90 b54 b4 (neg2 b77)
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b92 : ¬ v 92 := u3x1 (d1610 v h) (neg2 b58) (neg2 b86)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : v 19 := u3x2 h.g3.c452 (neg2 b76) (neg2 b80)
  have b81 : ¬ v 81 := u5x4 (d1285 v h) (neg2 b76) (neg2 b20) (neg2 b80) (neg2 b26)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b56 : ¬ v 56 := u5x2 (d1525 v h) (neg2 b95) (neg2 b2) (neg2 b50) (neg2 b20)
  have b55 : v 55 := u2x0 h.g2.c424 b56
  have b21 : v 21 := u4x0 (d1319 v h) (neg2 b55) (neg2 b80) b89
  have b15 : ¬ v 15 := u4x1 h.g1.c197 (neg2 b13) (neg2 b19) (neg2 b21)
  exact u7x7 (d1493 v h) (neg2 b50) b75 (neg2 b20) (neg2 b86) b15 (neg2 b21) (neg2 b88)

theorem d2997 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 49 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b3 : v 3 := u4x2 (d2696 v h) (neg2 b49) (neg2 b52) (neg2 b77)
  have b4 : v 4 := u2x0 (d2996 v h) b74
  have b58 : v 58 := u2x1 h.g4.c541 (neg2 b95)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b62 : ¬ v 62 := u5x0 (d1773 v h) (neg2 b10) (neg2 b95) (neg2 b86) (neg2 b4)
  have b25 : ¬ v 25 := u4x2 h.g0.c136 (neg2 b3) (neg2 b4) (neg2 b26)
  have b115 : ¬ v 115 := u2x0 h.g5.c691 b62
  have b132 : ¬ v 132 := u3x0 h.g6.c821 (neg2 b58) b25
  exact u5x5 (d2683 v h) b132 b115 (neg2 b77) (neg2 b49) b98

theorem d2998 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr z)
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b53 : v 53 := u1x0 (d2987 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b4 : v 4 := u2x0 (d2996 v h) b74
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b97 : ¬ v 97 := u3x0 h.g4.c561 (neg2 b53) b13
  have b54 : ¬ v 54 := u5x1 (d2449 v h) b13 (neg2 b53) b97 b75
  have b50 : ¬ v 50 := u4x1 (d2923 v h) b13 (neg2 b77) (neg2 b53)
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b94 : ¬ v 94 := u3x0 (d2992 v h) (neg2 b59) (neg2 b49)
  have b56 : ¬ v 56 := u5x0 (d2967 v h) b98 (neg2 b49) (neg2 b4) (neg2 b77)
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b95 : ¬ v 95 := u3x0 (d2997 v h) (neg2 b49) b74
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  exact u9x9 (d1373 v h) (neg2 b93) (neg2 b25) (neg2 b81) (neg2 b4) (neg2 b49) (neg2 b5) (neg2 b77) b89 (neg2 b86)

theorem d2999 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 94 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  exact u4x4 (d2994 v h) (neg2 b94) (neg2 b13) (neg2 b50) (neg2 b2)

theorem d3000 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr z)
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b13 : v 13 := u2x0 (d2998 v h) b74
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b50 : ¬ v 50 := u3x0 (d2999 v h) (neg2 b94) (neg2 b13)
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b59 : ¬ v 59 := u3x1 (d2992 v h) (neg2 b94) (neg2 b49)
  exact u2x2 h.g2.c426 b59 b60

theorem d3001 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr z)
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b94 : ¬ v 94 := u2x0 (d3000 v h) b74
  have b4 : v 4 := u2x0 (d2996 v h) b74
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b115 : ¬ v 115 := u2x0 (d2687 v h) (neg2 b50)
  have b132 : ¬ v 132 := u2x0 (d2688 v h) (neg2 b50)
  have b2 : v 2 := u3x2 h.g3.c467 (neg2 b86) (neg2 b50)
  have b95 : ¬ v 95 := u5x0 (d2149 v h) (neg2 b52) (neg2 b4) (neg2 b50) (neg2 b2)
  have b92 : ¬ v 92 := u3x0 (d2962 v h) (neg2 b50) (neg2 b4)
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b27 : ¬ v 27 := u6x3 (d1273 v h) (neg2 b93) (neg2 b76) (neg2 b88) (neg2 b96) (neg2 b86)
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b58 : ¬ v 58 := u9x6 (d1281 v h) (neg2 b4) b132 b115 (neg2 b25) (neg2 b77) b91 (neg2 b81) (neg2 b86)
  exact u2x2 h.g2.c425 b57 b58

theorem d3002 (v : Nat → Prop) (h : Inputs v) : v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected z
  have b75 : ¬ v 75 := u1x0 (d2897 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b53 : v 53 := u1x0 (d2987 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b76 : v 76 := u3x2 h.g2.c432 b74 b75
  have b77 : v 77 := u2x1 h.g3.c449 (neg2 b76)
  have b4 : v 4 := u2x0 (d2996 v h) b74
  have b94 : ¬ v 94 := u2x0 (d3000 v h) b74
  have b50 : ¬ v 50 := u2x0 (d3001 v h) b74
  have b49 : v 49 := u2x0 h.g2.c421 b50
  have b97 : ¬ v 97 := u2x0 (d2725 v h) (neg2 b49)
  have b5 : v 5 := u3x2 h.g3.c484 (neg2 b88) (neg2 b49)
  have b3 : v 3 := u4x2 (d2696 v h) (neg2 b49) (neg2 b52) (neg2 b77)
  have b60 : ¬ v 60 := u6x5 (d1387 v h) (neg2 b49) (neg2 b5) b74 (neg2 b76) (neg2 b86)
  have b95 : ¬ v 95 := u3x0 (d2997 v h) (neg2 b49) b74
  have b54 : ¬ v 54 := u5x0 (d2966 v h) (neg2 b53) (neg2 b3) b97 (neg2 b4)
  have b98 : ¬ v 98 := u2x0 h.g4.c566 b60
  have b96 : v 96 := u3x2 h.g4.c532 b94 b95
  have b89 : ¬ v 89 := u2x0 h.g3.c491 b54
  have b56 : ¬ v 56 := u5x0 (d2967 v h) b98 (neg2 b49) (neg2 b4) (neg2 b77)
  have b81 : v 81 := u2x1 h.g4.c549 (neg2 b96)
  have b92 : ¬ v 92 := u2x0 h.g3.c516 b56
  have b25 : v 25 := u3x2 h.g3.c453 (neg2 b76) (neg2 b81)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  exact u9x9 (d1373 v h) (neg2 b93) (neg2 b25) (neg2 b81) (neg2 b4) (neg2 b49) (neg2 b5) (neg2 b77) b89 (neg2 b86)

theorem d3003 (v : Nat → Prop) (h : Inputs v) : v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected z
  have b74 : v 74 := u1x0 (d3002 v h) 
  exact u2x2 h.g2.c433 (neg2 b74) b49

theorem d3005 (v : Nat → Prop) (h : Inputs v) : v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected z
  have b74 : v 74 := u1x0 (d3002 v h) 
  have b53 : v 53 := u1x0 (d2987 v h) 
  exact u3x3 h.g2.c435 (neg2 b74) (neg2 b53) b13

theorem d3006 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected z)
  have b49 : v 49 := u1x0 (d3003 v h) 
  exact u2x2 (d2724 v h) (neg2 b114) (neg2 b49)

theorem d3007 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 := by
  apply Classical.byContradiction
  intro rejected
  have b97 : v 97 := Classical.byContradiction (fun z => rejected z)
  have b49 : v 49 := u1x0 (d3003 v h) 
  exact u2x2 (d2725 v h) (neg2 b97) (neg2 b49)

theorem d3008 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 := by
  apply Classical.byContradiction
  intro rejected
  have b131 : v 131 := Classical.byContradiction (fun z => rejected z)
  have b49 : v 49 := u1x0 (d3003 v h) 
  exact u2x2 (d2715 v h) (neg2 b131) (neg2 b49)

theorem d3009 (v : Nat → Prop) (h : Inputs v) : v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected z
  have b49 : v 49 := u1x0 (d3003 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  exact u3x3 h.g3.c484 (neg2 b88) (neg2 b49) b5

theorem d3010 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b49 : v 49 := u1x0 (d3003 v h) 
  have b74 : v 74 := u1x0 (d3002 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b63 : ¬ v 63 := u4x3 (d1855 v h) (neg2 b88) (neg2 b57) (neg2 b74)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b59 : ¬ v 59 := u3x1 (d2992 v h) (neg2 b94) (neg2 b49)
  have b60 : v 60 := u2x1 h.g2.c426 b59
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  exact u5x5 (d1444 v h) (neg2 b60) (neg2 b86) (neg2 b46) (neg2 b92) (neg2 b44)

theorem d3011 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected z)
  have b53 : v 53 := u1x0 (d2987 v h) 
  have b49 : v 49 := u1x0 (d3003 v h) 
  have b74 : v 74 := u1x0 (d3002 v h) 
  have b5 : v 5 := u1x0 (d3009 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b114 : ¬ v 114 := u1x0 (d3006 v h) 
  have b97 : ¬ v 97 := u1x0 (d3007 v h) 
  have b131 : ¬ v 131 := u1x0 (d3008 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b57 : v 57 := u2x1 h.g4.c533 (neg2 b94)
  have b17 : v 17 := u3x2 h.g4.c536 (neg2 b94) (neg2 b53)
  have b9 : v 9 := u3x2 h.g4.c534 (neg2 b94) (neg2 b49)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b15 : ¬ v 15 := u4x2 h.g0.c26 (neg2 b5) (neg2 b9) (neg2 b17)
  have b92 : ¬ v 92 := u2x0 (d3010 v h) (neg2 b94)
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b21 : v 21 := u4x0 (d2804 v h) (neg2 b80) b15 (neg2 b88)
  exact u4x4 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25) (neg2 b27)

theorem d3013 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr z)
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  have b114 : ¬ v 114 := u1x0 (d3006 v h) 
  have b97 : ¬ v 97 := u1x0 (d3007 v h) 
  have b131 : ¬ v 131 := u1x0 (d3008 v h) 
  have b94 : ¬ v 94 := u1x0 (d3011 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b74 : v 74 := u1x0 (d3002 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b26 : v 26 := u4x2 (d2059 v h) (neg2 b86) b94 b4
  have b93 : v 93 := u3x2 h.g3.c507 b91 b92
  have b80 : v 80 := u2x1 h.g3.c524 (neg2 b93)
  have b20 : v 20 := u4x0 (d1483 v h) (neg2 b80) (neg2 b86) b4
  have b19 : v 19 := u5x0 (d2467 v h) (neg2 b80) b131 b114 b97
  have b63 : ¬ v 63 := u4x3 (d1885 v h) (neg2 b74) (neg2 b86) (neg2 b20)
  have b25 : ¬ v 25 := u4x2 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b26)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b81 : ¬ v 81 := u3x0 (d2542 v h) (neg2 b74) b25
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b96 : ¬ v 96 := u2x0 h.g4.c549 b81
  have b95 : v 95 := u3x1 h.g4.c532 b94 b96
  have b47 : v 47 := u3x2 h.g4.c548 (neg2 b95) (neg2 b64)
  have b23 : ¬ v 23 := u4x1 h.g2.c323 (neg2 b20) (neg2 b44) (neg2 b47)
  have b55 : v 55 := u4x0 (d2662 v h) b23 b94 b92
  have b21 : v 21 := u3x2 h.g3.c486 (neg2 b88) (neg2 b55)
  have b61 : ¬ v 61 := u5x0 (d2929 v h) (neg2 b19) (neg2 b74) (neg2 b21) (neg2 b88)
  have b62 : v 62 := u2x1 h.g2.c427 b61
  have b38 : v 38 := u3x2 h.g3.c472 (neg2 b86) (neg2 b62)
  have b41 : v 41 := u3x2 h.g4.c547 (neg2 b95) (neg2 b62)
  exact u4x4 h.g2.c413 (neg2 b38) (neg2 b41) (neg2 b44) (neg2 b47)

theorem d3014 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected z)
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b74 : v 74 := u1x0 (d3002 v h) 
  have b56 : v 56 := u2x1 h.g3.c516 (neg2 b92)
  have b58 : ¬ v 58 := u3x0 (d1610 v h) (neg2 b92) (neg2 b86)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  have b57 : v 57 := u2x0 h.g2.c425 b58
  have b63 : ¬ v 63 := u4x3 (d1885 v h) (neg2 b74) (neg2 b86) (neg2 b20)
  have b27 : v 27 := u3x2 h.g3.c487 (neg2 b88) (neg2 b57)
  have b25 : v 25 := u3x2 h.g2.c437 (neg2 b74) (neg2 b57)
  have b64 : v 64 := u2x1 h.g2.c428 b63
  have b44 : v 44 := u3x2 h.g3.c473 (neg2 b86) (neg2 b64)
  have b46 : v 46 := u3x2 h.g3.c523 (neg2 b92) (neg2 b64)
  have b60 : ¬ v 60 := u5x0 (d1444 v h) (neg2 b86) (neg2 b46) (neg2 b92) (neg2 b44)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b33 : v 33 := u3x2 h.g3.c488 (neg2 b88) (neg2 b59)
  have b31 : v 31 := u3x2 h.g2.c438 (neg2 b74) (neg2 b59)
  exact u4x4 h.g2.c332 (neg2 b25) (neg2 b27) (neg2 b31) (neg2 b33)

theorem d3015 (v : Nat → Prop) (h : Inputs v) : v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected z
  have b92 : ¬ v 92 := u1x0 (d3014 v h) 
  have b91 : ¬ v 91 := u1x0 (d2950 v h) 
  exact u3x3 h.g3.c507 b91 b92 b93

theorem d3016 (v : Nat → Prop) (h : Inputs v) : v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected z
  have b92 : ¬ v 92 := u1x0 (d3014 v h) 
  exact u2x2 (d3013 v h) b92 b4

theorem d3017 (v : Nat → Prop) (h : Inputs v) : v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected z
  have b93 : v 93 := u1x0 (d3015 v h) 
  exact u2x2 h.g3.c524 (neg2 b93) b80

theorem d3018 (v : Nat → Prop) (h : Inputs v) : v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected z
  have b80 : v 80 := u1x0 (d3017 v h) 
  have b131 : ¬ v 131 := u1x0 (d3008 v h) 
  have b97 : ¬ v 97 := u1x0 (d3007 v h) 
  have b114 : ¬ v 114 := u1x0 (d3006 v h) 
  exact u5x5 (d2467 v h) b19 (neg2 b80) b131 b114 b97

theorem d3020 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b19 : v 19 := u1x0 (d3018 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b13 : v 13 := u1x0 (d3005 v h) 
  have b27 : ¬ v 27 := u4x3 h.g1.c212 (neg2 b13) (neg2 b15) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g1.c197 (neg2 b13) (neg2 b15) (neg2 b19)
  have b57 : ¬ v 57 := u3x1 h.g3.c487 (neg2 b88) b27
  have b55 : ¬ v 55 := u3x1 h.g3.c486 (neg2 b88) b21
  have b58 : v 58 := u2x1 h.g2.c425 b57
  have b56 : v 56 := u2x1 h.g2.c424 b55
  have b26 : v 26 := u3x2 h.g3.c470 (neg2 b86) (neg2 b58)
  have b20 : v 20 := u3x2 h.g3.c469 (neg2 b86) (neg2 b56)
  exact u4x4 h.g1.c271 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d3023 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected z)
  have b52 : v 52 := u1x0 (d2867 v h) 
  have b86 : v 86 := u1x0 (d2866 v h) 
  have b4 : v 4 := u1x0 (d3016 v h) 
  have b74 : v 74 := u1x0 (d3002 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  have b60 : ¬ v 60 := u4x3 (d1364 v h) (neg2 b95) (neg2 b4) (neg2 b86)
  have b10 : v 10 := u3x2 h.g4.c543 (neg2 b95) (neg2 b52)
  have b59 : v 59 := u2x0 h.g2.c426 b60
  have b62 : ¬ v 62 := u5x0 (d1773 v h) (neg2 b10) (neg2 b95) (neg2 b86) (neg2 b4)
  have b61 : ¬ v 61 := u4x1 (d1445 v h) (neg2 b74) (neg2 b59) (neg2 b88)
  exact u2x2 h.g2.c427 b61 b62

theorem d3024 (v : Nat → Prop) (h : Inputs v) : v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected z
  have b95 : ¬ v 95 := u1x0 (d3023 v h) 
  have b94 : ¬ v 94 := u1x0 (d3011 v h) 
  exact u3x3 h.g4.c532 b94 b95 b96

theorem d3025 (v : Nat → Prop) (h : Inputs v) : v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected z
  have b96 : v 96 := u1x0 (d3024 v h) 
  exact u2x2 h.g4.c549 (neg2 b96) b81

theorem d3027 (v : Nat → Prop) (h : Inputs v) : v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected z
  have b81 : v 81 := u1x0 (d3025 v h) 
  have b74 : v 74 := u1x0 (d3002 v h) 
  exact u3x3 (d2542 v h) (neg2 b81) (neg2 b74) b25

theorem d3031 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected z)
  have b25 : v 25 := u1x0 (d3027 v h) 
  exact u2x2 (d3020 v h) (neg2 b15) (neg2 b25)

theorem d3043 (v : Nat → Prop) (h : Inputs v) : v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected z
  have b15 : ¬ v 15 := u1x0 (d3031 v h) 
  have b80 : v 80 := u1x0 (d3017 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  exact u4x4 (d2804 v h) b21 (neg2 b80) b15 (neg2 b88)

theorem d3053 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected z)
  have b21 : v 21 := u1x0 (d3043 v h) 
  have b25 : v 25 := u1x0 (d3027 v h) 
  have b19 : v 19 := u1x0 (d3018 v h) 
  exact u4x4 h.g1.c272 (neg2 b19) (neg2 b21) (neg2 b25) (neg2 b27)

theorem d3056 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected z)
  have b27 : ¬ v 27 := u1x0 (d3053 v h) 
  have b88 : v 88 := u1x0 (d2986 v h) 
  exact u3x3 h.g3.c487 (neg2 b88) (neg2 b57) b27

theorem d3061 (v : Nat → Prop) (h : Inputs v) : v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected z
  have b57 : ¬ v 57 := u1x0 (d3056 v h) 
  exact u2x2 h.g2.c425 b57 b58

theorem d3068 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected z)
  have b58 : v 58 := u1x0 (d3061 v h) 
  have b27 : ¬ v 27 := u1x0 (d3053 v h) 
  exact u3x3 h.g5.c621 (neg2 b104) (neg2 b58) b27

theorem d3069 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected z)
  have b58 : v 58 := u1x0 (d3061 v h) 
  have b27 : ¬ v 27 := u1x0 (d3053 v h) 
  exact u3x3 h.g6.c871 (neg2 b138) (neg2 b58) b27

theorem d3070 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected z)
  have b58 : v 58 := u1x0 (d3061 v h) 
  have b27 : ¬ v 27 := u1x0 (d3053 v h) 
  exact u3x3 h.g5.c746 (neg2 b121) (neg2 b58) b27

theorem d3080 (v : Nat → Prop) (h : Inputs v) : False := by
  have b138 : ¬ v 138 := u1x0 (d3069 v h) 
  have b104 : ¬ v 104 := u1x0 (d3068 v h) 
  have b15 : ¬ v 15 := u1x0 (d3031 v h) 
  have b27 : ¬ v 27 := u1x0 (d3053 v h) 
  have b121 : ¬ v 121 := u1x0 (d3070 v h) 
  have b81 : v 81 := u1x0 (d3025 v h) 
  have b53 : v 53 := u1x0 (d2987 v h) 
  exact u7x7 (d2375 v h) (neg2 b81) b27 b121 b104 b138 b15 (neg2 b53)

theorem propositionalConflict (v : Nat → Prop) (h : Inputs v) : False := d3080 v h
end Cached8101.SixReverse
