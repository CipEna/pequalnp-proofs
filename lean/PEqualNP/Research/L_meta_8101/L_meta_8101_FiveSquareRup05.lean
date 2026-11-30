import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSquareRup04

namespace Cached8101.FiveSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d3770 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected z)
  have b98 : ¬ v 98 := u1x0 (d3768 v h) 
  exact u2x2 (d2210 v h) (neg2 b102) b98

theorem d3771 (v : Nat → Prop) (h : Inputs v) : v 99 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : ¬ v 99 := fun z => rejected z
  have b98 : ¬ v 98 := u1x0 (d3768 v h) 
  have b100 : ¬ v 100 := u1x0 (d3729 v h) 
  exact u3x3 (d2456 v h) b100 b99 b98

theorem d3772 (v : Nat → Prop) (h : Inputs v) : v 103 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : ¬ v 103 := fun z => rejected z
  have b102 : ¬ v 102 := u1x0 (d3770 v h) 
  have b104 : ¬ v 104 := u1x0 (d3727 v h) 
  exact u3x3 (d2457 v h) b103 b104 b102

theorem d3773 (v : Nat → Prop) (h : Inputs v) : v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected z
  have b99 : v 99 := u1x0 (d3771 v h) 
  exact u2x2 h.g4.c588 (neg2 b99) b78

theorem d3775 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected z)
  have b99 : v 99 := u1x0 (d3771 v h) 
  exact u2x2 h.g13.c2094 (neg2 b96) (neg2 b99)

theorem d3776 (v : Nat → Prop) (h : Inputs v) : v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected z
  have b103 : v 103 := u1x0 (d3772 v h) 
  exact u2x2 h.g4.c628 (neg2 b103) b79

theorem d3777 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected z)
  have b103 : v 103 := u1x0 (d3772 v h) 
  exact u2x2 (d2417 v h) (neg2 b103) (neg2 b91)

theorem d3778 (v : Nat → Prop) (h : Inputs v) : v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected z
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b98 : ¬ v 98 := u1x0 (d3768 v h) 
  exact u3x3 (d2209 v h) (neg2 b103) b26 b98

theorem d3779 (v : Nat → Prop) (h : Inputs v) : v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected z
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  exact u3x3 h.g4.c592 (neg2 b99) (neg2 b79) b32

theorem d3780 (v : Nat → Prop) (h : Inputs v) : v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected z
  have b91 : ¬ v 91 := u1x0 (d3777 v h) 
  exact u2x2 (d2454 v h) b90 b91

theorem d3781 (v : Nat → Prop) (h : Inputs v) : v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected z
  have b90 : v 90 := u1x0 (d3780 v h) 
  exact u2x2 h.g4.c500 (neg2 b90) b69

theorem d3784 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 := by
  apply Classical.byContradiction
  intro rejected
  have b147 : v 147 := Classical.byContradiction (fun z => rejected z)
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  exact u3x3 (d2315 v h) (neg2 b147) (neg2 b90) (neg2 b69)

theorem d3785 (v : Nat → Prop) (h : Inputs v) : v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected z
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u3x3 h.g4.c502 (neg2 b90) (neg2 b51) b2

theorem d3788 (v : Nat → Prop) (h : Inputs v) : v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected z
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  exact u3x3 h.g3.c462 (neg2 b60) (neg2 b69) b3

theorem d3789 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 114 ∨ ¬ v 109 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b44 : v 44 := u3x2 h.g5.c712 (neg2 b114) (neg2 b88)
  exact u4x4 h.g2.c295 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d3790 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b167 : v 167 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b2 : v 2 := u1x0 (d3785 v h) 
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b11 : v 11 := u3x2 h.g7.c1045 (neg2 b167) (neg2 b51)
  have b20 : v 20 := u3x2 h.g7.c1047 (neg2 b167) (neg2 b70)
  exact u4x4 h.g0.c31 (neg2 b2) (neg2 b11) (neg2 b16) (neg2 b20)

theorem d3791 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 105 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b104 : ¬ v 104 := u1x0 (d3727 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b2 : v 2 := u1x0 (d3785 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b186 : ¬ v 186 := u1x0 (d3743 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b218 : ¬ v 218 := u1x0 (d3756 v h) 
  have b95 : ¬ v 95 := u3x2 (d3036 v h) b104 (neg2 b80)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b167 : ¬ v 167 := u2x0 (d3790 v h) (neg2 b70)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b162 : ¬ v 162 := u5x0 (d3503 v h) (neg2 b5) (neg2 b6) (neg2 b51) (neg2 b69)
  have b191 : ¬ v 191 := u2x0 h.g8.c1212 (neg2 b70)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b33 : ¬ v 33 := u4x1 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b38 : ¬ v 38 := u4x2 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b108 : ¬ v 108 := u3x0 h.g5.c673 (neg2 b79) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b113 : ¬ v 113 := u3x0 h.g5.c704 (neg2 b79) b30
  have b153 : ¬ v 153 := u3x0 h.g7.c964 (neg2 b80) b38
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b154 : ¬ v 154 := u3x0 h.g7.c971 (neg2 b87) b38
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b189 : ¬ v 189 := u4x2 h.g13.c1993 (neg2 b90) (neg2 b94) (neg2 b192)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b88 : ¬ v 88 := u4x0 (d3789 v h) (neg2 b114) (neg2 b109) (neg2 b70)
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b221 : ¬ v 221 := u2x0 h.g11.c1509 b165
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b219 : v 219 := u5x2 h.g11.c1479 (neg2 b79) b218 b220 b221
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g11.c1500 (neg2 b219) (neg2 b56) b33

theorem d3792 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 30 ∨ v 31 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b104 : ¬ v 104 := u1x0 (d3727 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b186 : ¬ v 186 := u1x0 (d3743 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b2 : v 2 := u1x0 (d3785 v h) 
  have b113 : ¬ v 113 := u3x0 h.g5.c704 (neg2 b79) b30
  have b118 : ¬ v 118 := u3x0 h.g5.c735 (neg2 b79) b31
  have b95 : ¬ v 95 := u3x2 (d3036 v h) b104 (neg2 b80)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b162 : ¬ v 162 := u5x0 (d3503 v h) (neg2 b5) (neg2 b6) (neg2 b51) (neg2 b69)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b191 : ¬ v 191 := u2x0 h.g8.c1212 (neg2 b70)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b33 : ¬ v 33 := u4x1 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b145 : ¬ v 145 := u3x1 h.g9.c1318 (neg2 b201) b30
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b119 : v 119 := u3x1 (d3072 v h) (neg2 b115) b118
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b45 : v 45 := u3x2 h.g5.c743 (neg2 b119) (neg2 b88)
  have b44 : v 44 := u3x2 h.g5.c712 (neg2 b114) (neg2 b88)
  exact u4x4 h.g1.c112 (neg2 b2) (neg2 b5) (neg2 b44) (neg2 b45)

theorem d3793 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 178 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b104 : ¬ v 104 := u1x0 (d3727 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  have b194 : ¬ v 194 := u1x0 (d3747 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b254 : ¬ v 254 := u1x0 (d3767 v h) 
  have b256 : ¬ v 256 := u1x0 (d3735 v h) 
  have b147 : ¬ v 147 := u1x0 (d3784 v h) 
  have b186 : ¬ v 186 := u1x0 (d3743 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b218 : ¬ v 218 := u1x0 (d3756 v h) 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b31 : ¬ v 31 := u3x0 (d3791 v h) (neg2 b105) (neg2 b80)
  have b95 : ¬ v 95 := u3x2 (d3036 v h) b104 (neg2 b80)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b167 : ¬ v 167 := u2x0 (d3790 v h) (neg2 b70)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b33 : ¬ v 33 := u4x1 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b18 : ¬ v 18 := u4x1 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b200 : ¬ v 200 := u7x1 (d2445 v h) (neg2 b99) (neg2 b32) (neg2 b178) b95 b18 (neg2 b51)
  have b148 : ¬ v 148 := u3x0 h.g6.c932 (neg2 b79) b30
  have b201 : ¬ v 201 := u4x0 (d3792 v h) b30 b31 (neg2 b80)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b197 : ¬ v 197 := u4x2 h.g14.c2150 (neg2 b99) (neg2 b103) (neg2 b199)
  have b255 : ¬ v 255 := u7x6 (d2191 v h) (neg2 b103) (neg2 b99) b197 (neg2 b199) b194 (neg2 b80)
  have b219 : ¬ v 219 := u3x0 h.g11.c1500 (neg2 b56) b33
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b221 : ¬ v 221 := u2x0 h.g11.c1509 b165
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b220 : v 220 := u5x3 h.g11.c1479 (neg2 b79) b218 b219 b221
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  exact u3x3 h.g11.c1504 (neg2 b220) (neg2 b110) b30

theorem d3794 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 220 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b104 : ¬ v 104 := u1x0 (d3727 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b194 : ¬ v 194 := u1x0 (d3747 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b254 : ¬ v 254 := u1x0 (d3767 v h) 
  have b256 : ¬ v 256 := u1x0 (d3735 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b218 : ¬ v 218 := u1x0 (d3756 v h) 
  have b95 : ¬ v 95 := u3x2 (d3036 v h) b104 (neg2 b80)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b167 : ¬ v 167 := u2x0 (d3790 v h) (neg2 b70)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b33 : ¬ v 33 := u4x1 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b197 : ¬ v 197 := u4x2 h.g14.c2150 (neg2 b99) (neg2 b103) (neg2 b199)
  have b255 : ¬ v 255 := u7x6 (d2191 v h) (neg2 b103) (neg2 b99) b197 (neg2 b199) b194 (neg2 b80)
  have b219 : ¬ v 219 := u3x0 h.g11.c1500 (neg2 b56) b33
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b221 : v 221 := u5x4 h.g11.c1479 (neg2 b79) b218 b219 b220
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b165 : v 165 := u2x1 h.g11.c1509 (neg2 b221)
  exact u3x3 (d2470 v h) b169 (neg2 b165) b167

theorem d3795 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b104 : ¬ v 104 := u1x0 (d3727 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b95 : ¬ v 95 := u3x2 (d3036 v h) b104 (neg2 b80)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b162 : ¬ v 162 := u5x0 (d3503 v h) (neg2 b5) (neg2 b6) (neg2 b51) (neg2 b69)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b191 : ¬ v 191 := u2x0 h.g8.c1212 (neg2 b70)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b33 : ¬ v 33 := u4x1 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b31 : ¬ v 31 := u3x0 (d3791 v h) (neg2 b105) (neg2 b80)
  have b118 : ¬ v 118 := u3x0 h.g5.c735 (neg2 b79) b31
  have b29 : ¬ v 29 := u3x0 (d3793 v h) (neg2 b178) (neg2 b80)
  have b108 : ¬ v 108 := u3x0 h.g5.c673 (neg2 b79) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b199 : ¬ v 199 := u3x0 (d3794 v h) b220 (neg2 b80)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b119 : v 119 := u3x1 (d3072 v h) (neg2 b115) b118
  exact u3x3 h.g5.c743 (neg2 b119) (neg2 b88) b45

theorem d3796 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected z)
  have b104 : ¬ v 104 := u1x0 (d3727 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b176 : ¬ v 176 := u1x0 (d3740 v h) 
  have b177 : ¬ v 177 := u1x0 (d3741 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b142 : ¬ v 142 := u1x0 (d3769 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b95 : ¬ v 95 := u3x2 (d3036 v h) b104 (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b25 : ¬ v 25 := u4x0 h.g3.c352 (neg2 b26) (neg2 b39) (neg2 b40)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b191 : ¬ v 191 := u2x0 h.g8.c1212 (neg2 b70)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b178 : ¬ v 178 := u2x0 (d3795 v h) (neg2 b80)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b192 : ¬ v 192 := u4x3 h.g13.c1903 (neg2 b60) (neg2 b94) (neg2 b179)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b87 : v 87 := u9x4 (d3081 v h) (neg2 b150) (neg2 b5) b25 (neg2 b90) (neg2 b179) (neg2 b69) (neg2 b6) (neg2 b78)
  have b36 : v 36 := u5x0 (d3714 v h) (neg2 b87) (neg2 b80) (neg2 b140) b142
  have b38 : ¬ v 38 := u4x3 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b36)
  have b153 : ¬ v 153 := u3x0 h.g7.c964 (neg2 b80) b38
  have b154 : ¬ v 154 := u3x0 h.g7.c971 (neg2 b87) b38
  exact u4x4 (d2467 v h) b152 b154 (neg2 b150) b153

theorem d3797 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 := by
  apply Classical.byContradiction
  intro rejected
  have b108 : v 108 := Classical.byContradiction (fun z => rejected z)
  have b80 : ¬ v 80 := u1x0 (d3796 v h) 
  exact u2x2 h.g5.c668 (neg2 b108) b80

theorem d3798 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected z)
  have b80 : ¬ v 80 := u1x0 (d3796 v h) 
  exact u2x2 h.g5.c699 (neg2 b113) b80

theorem d3799 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected z)
  have b80 : ¬ v 80 := u1x0 (d3796 v h) 
  exact u2x2 h.g5.c730 (neg2 b118) b80

theorem d3800 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : v 123 := Classical.byContradiction (fun z => rejected z)
  have b80 : ¬ v 80 := u1x0 (d3796 v h) 
  exact u2x2 h.g5.c761 (neg2 b123) b80

theorem d3801 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 := by
  apply Classical.byContradiction
  intro rejected
  have b128 : v 128 := Classical.byContradiction (fun z => rejected z)
  have b80 : ¬ v 80 := u1x0 (d3796 v h) 
  exact u2x2 h.g5.c792 (neg2 b128) b80

theorem d3803 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected z)
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b33 : v 33 := u3x2 h.g7.c1025 (neg2 b163) (neg2 b79)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b47 : v 47 := u3x2 h.g4.c634 (neg2 b103) (neg2 b81)
  exact u4x4 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b46) (neg2 b47)

theorem d3804 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 30 ∨ ¬ v 94 ∨ ¬ v 109 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b163 : ¬ v 163 := u1x0 (d3803 v h) 
  have b186 : ¬ v 186 := u1x0 (d3743 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b113 : ¬ v 113 := u1x0 (d3798 v h) 
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b162 : ¬ v 162 := u5x0 (d3503 v h) (neg2 b5) (neg2 b6) (neg2 b51) (neg2 b69)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b145 : ¬ v 145 := u3x1 h.g9.c1318 (neg2 b201) b30
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b114 : ¬ v 114 := u4x1 (d3789 v h) (neg2 b88) (neg2 b109) (neg2 b70)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  exact u3x3 (d3071 v h) (neg2 b110) b114 b113

theorem d3805 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ ¬ v 195 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b219 : v 219 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b57 : v 57 := u2x1 h.g11.c1494 (neg2 b219)
  have b33 : v 33 := u3x2 h.g11.c1500 (neg2 b219) (neg2 b56)
  have b34 : v 34 := u3x2 h.g9.c1307 (neg2 b199) (neg2 b57)
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  exact u4x4 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b33) (neg2 b34)

theorem d3806 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 94 ∨ ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b108 : ¬ v 108 := u1x0 (d3797 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b2 : v 2 := u1x0 (d3785 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b194 : ¬ v 194 := u1x0 (d3747 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b218 : ¬ v 218 := u1x0 (d3756 v h) 
  have b186 : ¬ v 186 := u1x0 (d3743 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b113 : ¬ v 113 := u1x0 (d3798 v h) 
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b167 : ¬ v 167 := u2x0 (d3790 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b201 : ¬ v 201 := u4x0 (d3804 v h) b30 (neg2 b94) (neg2 b109)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b197 : ¬ v 197 := u4x2 h.g14.c2150 (neg2 b99) (neg2 b103) (neg2 b199)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b219 : ¬ v 219 := u3x0 (d3805 v h) (neg2 b195) (neg2 b199)
  have b221 : v 221 := u5x4 h.g11.c1479 (neg2 b79) b218 b219 b220
  have b165 : v 165 := u2x1 h.g11.c1509 (neg2 b221)
  have b145 : ¬ v 145 := u3x1 h.g11.c1511 (neg2 b221) b30
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b114 : ¬ v 114 := u4x1 (d3789 v h) (neg2 b88) (neg2 b109) (neg2 b70)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  exact u3x3 (d3071 v h) (neg2 b110) b114 b113

theorem d3807 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 219 ∨ v 30 ∨ v 167 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b147 : ¬ v 147 := u1x0 (d3784 v h) 
  have b186 : ¬ v 186 := u1x0 (d3743 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b218 : ¬ v 218 := u1x0 (d3756 v h) 
  have b148 : ¬ v 148 := u3x0 h.g6.c932 (neg2 b79) b30
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b221 : ¬ v 221 := u2x0 h.g11.c1509 b165
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b220 : v 220 := u5x3 h.g11.c1479 (neg2 b79) b218 b219 b221
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  exact u3x3 h.g11.c1504 (neg2 b220) (neg2 b110) b30

theorem d3808 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 95 ∨ ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b108 : ¬ v 108 := u1x0 (d3797 v h) 
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b194 : ¬ v 194 := u1x0 (d3747 v h) 
  have b254 : ¬ v 254 := u1x0 (d3767 v h) 
  have b256 : ¬ v 256 := u1x0 (d3735 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b167 : ¬ v 167 := u2x0 (d3790 v h) (neg2 b70)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b18 : ¬ v 18 := u4x1 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b200 : ¬ v 200 := u7x1 (d2445 v h) (neg2 b99) (neg2 b32) (neg2 b178) b95 b18 (neg2 b51)
  have b201 : ¬ v 201 := u4x0 (d3804 v h) b30 (neg2 b94) (neg2 b109)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b196 : ¬ v 196 := u4x2 h.g14.c2149 (neg2 b99) (neg2 b103) (neg2 b199)
  have b197 : ¬ v 197 := u4x2 h.g14.c2150 (neg2 b99) (neg2 b103) (neg2 b199)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b219 : ¬ v 219 := u3x0 (d3805 v h) (neg2 b195) (neg2 b199)
  have b88 : v 88 := u4x0 (d3807 v h) b219 b30 b167
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b46 : v 46 := u3x2 h.g13.c1843 (neg2 b255) (neg2 b55)
  exact u4x4 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b43) (neg2 b46)

theorem d3809 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 31 ∨ v 162 ∨ v 191 ∨ ¬ v 6 ∨ ¬ v 109 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b163 : ¬ v 163 := u1x0 (d3803 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b118 : ¬ v 118 := u1x0 (d3799 v h) 
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b119 : v 119 := u3x1 (d3072 v h) (neg2 b115) b118
  exact u3x3 h.g5.c743 (neg2 b119) (neg2 b88) b45

theorem d3810 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b108 : ¬ v 108 := u1x0 (d3797 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b194 : ¬ v 194 := u1x0 (d3747 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b218 : ¬ v 218 := u1x0 (d3756 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b118 : ¬ v 118 := u1x0 (d3799 v h) 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b191 : ¬ v 191 := u4x3 h.g13.c1901 (neg2 b60) (neg2 b94) (neg2 b178)
  have b167 : ¬ v 167 := u2x0 (d3790 v h) (neg2 b70)
  have b162 : ¬ v 162 := u5x0 (d3503 v h) (neg2 b5) (neg2 b6) (neg2 b51) (neg2 b69)
  have b31 : ¬ v 31 := u3x0 (d3806 v h) (neg2 b94) (neg2 b178)
  have b29 : ¬ v 29 := u3x0 (d3808 v h) b95 (neg2 b178)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b201 : ¬ v 201 := u6x0 (d3809 v h) b31 b162 b191 (neg2 b6) (neg2 b109)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b196 : ¬ v 196 := u4x2 h.g14.c2149 (neg2 b99) (neg2 b103) (neg2 b199)
  have b197 : ¬ v 197 := u4x2 h.g14.c2150 (neg2 b99) (neg2 b103) (neg2 b199)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b219 : ¬ v 219 := u3x0 (d3805 v h) (neg2 b195) (neg2 b199)
  have b221 : v 221 := u5x4 h.g11.c1479 (neg2 b79) b218 b219 b220
  have b165 : v 165 := u2x1 h.g11.c1509 (neg2 b221)
  have b150 : ¬ v 150 := u3x1 h.g11.c1512 (neg2 b221) b31
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b119 : v 119 := u3x1 (d3072 v h) (neg2 b115) b118
  exact u3x3 h.g5.c743 (neg2 b119) (neg2 b88) b45

theorem d3811 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 160 ∨ ¬ v 29 ∨ ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b108 : ¬ v 108 := u1x0 (d3797 v h) 
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b250 : ¬ v 250 := u1x0 (d3766 v h) 
  have b95 : v 95 := u2x0 (d3810 v h) (neg2 b178)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  have b157 : ¬ v 157 := u6x3 (d2440 v h) (neg2 b95) (neg2 b18) (neg2 b178) (neg2 b32) (neg2 b51)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b19 : v 19 := u3x2 h.g4.c631 (neg2 b103) (neg2 b77)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b39 : v 39 := u16x9 (d3190 v h) b88 b152 b15 b25 b22 b17 b158 (neg2 b77) b157 (neg2 b78) (neg2 b26) (neg2 b19) b108 (neg2 b90) (neg2 b60)
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b38 : ¬ v 38 := u4x2 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b253 : ¬ v 253 := u3x0 h.g12.c1821 (neg2 b160) b40
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  exact u3x3 h.g12.c1804 (neg2 b251) (neg2 b54) b38

theorem d3812 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 29 ∨ ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b108 : ¬ v 108 := u1x0 (d3797 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b254 : ¬ v 254 := u1x0 (d3767 v h) 
  have b256 : ¬ v 256 := u1x0 (d3735 v h) 
  have b163 : ¬ v 163 := u1x0 (d3803 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b95 : v 95 := u2x0 (d3810 v h) (neg2 b178)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b173 : ¬ v 173 := u5x0 (d2816 v h) (neg2 b18) (neg2 b79) (neg2 b32) (neg2 b77)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b88 : v 88 := u4x0 (d3811 v h) (neg2 b160) (neg2 b29) (neg2 b178)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b40 : v 40 := u3x2 h.g7.c1033 (neg2 b164) (neg2 b87)
  have b38 : v 38 := u10x4 (d3191 v h) (neg2 b109) b253 (neg2 b88) b152 b17 (neg2 b31) (neg2 b77) (neg2 b29) (neg2 b51)
  exact u4x4 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38) (neg2 b40)

theorem d3813 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b108 : ¬ v 108 := u1x0 (d3797 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b194 : ¬ v 194 := u1x0 (d3747 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b2 : v 2 := u1x0 (d3785 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b250 : ¬ v 250 := u1x0 (d3766 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b95 : v 95 := u2x0 (d3810 v h) (neg2 b178)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b19 : v 19 := u3x2 h.g4.c631 (neg2 b103) (neg2 b77)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b199 : ¬ v 199 := u11x0 (d3226 v h) b212 (neg2 b87) b192 b196 b216 (neg2 b95) (neg2 b99) (neg2 b103) (neg2 b51) (neg2 b19)
  have b160 : ¬ v 160 := u3x0 (d3812 v h) (neg2 b29) (neg2 b178)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b197 : ¬ v 197 := u4x2 h.g14.c2151 (neg2 b99) (neg2 b103) (neg2 b200)
  have b193 : ¬ v 193 := u4x2 h.g13.c2121 (neg2 b95) (neg2 b103) (neg2 b200)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b16 : ¬ v 16 := u4x2 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b19)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b30 : v 30 := u10x3 (d3298 v h) (neg2 b200) b192 b212 b16 b17 (neg2 b103) b187 (neg2 b95) (neg2 b51)
  have b170 : ¬ v 170 := u9x2 (d3177 v h) (neg2 b30) (neg2 b29) (neg2 b78) (neg2 b26) (neg2 b19) b96 (neg2 b90) (neg2 b60)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b39 : v 39 := u3x2 h.g12.c1805 (neg2 b251) (neg2 b55)
  have b38 : v 38 := u3x2 h.g12.c1804 (neg2 b251) (neg2 b54)
  exact u4x4 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38) (neg2 b39)

theorem d3814 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 160 ∨ ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b218 : ¬ v 218 := u1x0 (d3756 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b163 : ¬ v 163 := u1x0 (d3803 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b194 : ¬ v 194 := u1x0 (d3747 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b210 : ¬ v 210 := u1x0 (d3754 v h) 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b29 : ¬ v 29 := u2x0 (d3813 v h) (neg2 b178)
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b95 : v 95 := u2x0 (d3810 v h) (neg2 b178)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b221 : ¬ v 221 := u3x0 h.g11.c1514 (neg2 b160) b33
  have b219 : v 219 := u5x2 h.g11.c1479 (neg2 b79) b218 b220 b221
  have b57 : v 57 := u2x1 h.g11.c1494 (neg2 b219)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  have b157 : ¬ v 157 := u6x3 (d2440 v h) (neg2 b95) (neg2 b18) (neg2 b178) (neg2 b32) (neg2 b51)
  have b19 : v 19 := u3x2 h.g4.c631 (neg2 b103) (neg2 b77)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  have b10 : v 10 := u3x2 h.g7.c1015 (neg2 b162) (neg2 b69)
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b5 : ¬ v 5 := u4x0 h.g0.c55 (neg2 b9) (neg2 b24) (neg2 b26)
  have b22 : ¬ v 22 := u4x2 h.g1.c151 (neg2 b3) (neg2 b10) (neg2 b26)
  have b15 : ¬ v 15 := u4x2 h.g1.c130 (neg2 b3) (neg2 b10) (neg2 b19)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b191 : v 191 := u6x5 (d3610 v h) (neg2 b51) b5 b192 b153 b154
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  exact u4x4 (d3673 v h) (neg2 b211) (neg2 b195) (neg2 b24) (neg2 b191)

theorem d3815 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b108 : ¬ v 108 := u1x0 (d3797 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b218 : ¬ v 218 := u1x0 (d3756 v h) 
  have b254 : ¬ v 254 := u1x0 (d3767 v h) 
  have b256 : ¬ v 256 := u1x0 (d3735 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b163 : ¬ v 163 := u1x0 (d3803 v h) 
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b194 : ¬ v 194 := u1x0 (d3747 v h) 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b29 : ¬ v 29 := u2x0 (d3813 v h) (neg2 b178)
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b95 : v 95 := u2x0 (d3810 v h) (neg2 b178)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b157 : ¬ v 157 := u6x3 (d2440 v h) (neg2 b95) (neg2 b18) (neg2 b178) (neg2 b32) (neg2 b51)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b19 : v 19 := u3x2 h.g4.c631 (neg2 b103) (neg2 b77)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b221 : ¬ v 221 := u3x0 h.g11.c1514 (neg2 b160) b33
  have b219 : v 219 := u5x2 h.g11.c1479 (neg2 b79) b218 b220 b221
  have b88 : v 88 := u3x0 (d3814 v h) (neg2 b160) (neg2 b178)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b35 : v 35 := u3x2 h.g11.c1501 (neg2 b219) (neg2 b58)
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b21 : ¬ v 21 := u4x1 h.g2.c270 (neg2 b18) (neg2 b32) (neg2 b35)
  have b28 : ¬ v 28 := u4x1 h.g3.c330 (neg2 b24) (neg2 b31) (neg2 b35)
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b191 : ¬ v 191 := u3x0 h.g8.c1218 (neg2 b58) b21
  have b195 : ¬ v 195 := u3x0 h.g9.c1263 (neg2 b58) b28
  have b40 : v 40 := u3x2 h.g7.c1033 (neg2 b164) (neg2 b87)
  have b38 : ¬ v 38 := u4x2 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b40)
  have b39 : ¬ v 39 := u4x2 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b40)
  have b154 : ¬ v 154 := u3x0 h.g7.c971 (neg2 b87) b38
  have b159 : ¬ v 159 := u3x0 h.g7.c1002 (neg2 b87) b39
  have b119 : v 119 := u7x5 (d3105 v h) b191 b152 b154 (neg2 b77) b17 b190
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b45 : v 45 := u3x2 h.g5.c743 (neg2 b119) (neg2 b88)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b22 : ¬ v 22 := u4x0 h.g3.c359 (neg2 b24) (neg2 b43) (neg2 b45)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  exact u3x3 h.g9.c1265 (neg2 b196) (neg2 b105) b22

theorem d3816 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 44 ∨ ¬ v 43 ∨ v 149 ∨ ¬ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b147 : ¬ v 147 := u1x0 (d3784 v h) 
  have b186 : ¬ v 186 := u1x0 (d3743 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b22 : v 22 := u3x2 h.g10.c1466 (neg2 b216) (neg2 b105)
  have b23 : ¬ v 23 := u4x1 h.g3.c358 (neg2 b22) (neg2 b43) (neg2 b44)
  have b148 : ¬ v 148 := u3x0 h.g6.c931 (neg2 b78) b23
  have b110 : ¬ v 110 := u3x1 h.g10.c1467 (neg2 b216) b23
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3817 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b108 : ¬ v 108 := u1x0 (d3797 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b218 : ¬ v 218 := u1x0 (d3756 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  have b147 : ¬ v 147 := u1x0 (d3784 v h) 
  have b186 : ¬ v 186 := u1x0 (d3743 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b29 : ¬ v 29 := u2x0 (d3813 v h) (neg2 b178)
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b95 : v 95 := u2x0 (d3810 v h) (neg2 b178)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b160 : ¬ v 160 := u2x0 (d3815 v h) (neg2 b178)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b219 : ¬ v 219 := u3x0 h.g11.c1500 (neg2 b56) b33
  have b221 : v 221 := u5x4 h.g11.c1479 (neg2 b79) b218 b219 b220
  have b165 : v 165 := u2x1 h.g11.c1509 (neg2 b221)
  have b192 : ¬ v 192 := u4x2 h.g13.c2119 (neg2 b95) (neg2 b103) (neg2 b199)
  have b196 : ¬ v 196 := u4x2 h.g14.c2149 (neg2 b99) (neg2 b103) (neg2 b199)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b19 : v 19 := u3x2 h.g4.c631 (neg2 b103) (neg2 b77)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b216 : ¬ v 216 := u5x0 (d3816 v h) (neg2 b44) (neg2 b43) b149 (neg2 b105)
  have b212 : v 212 := u11x1 (d3226 v h) (neg2 b199) (neg2 b87) b192 b196 b216 (neg2 b95) (neg2 b99) (neg2 b103) (neg2 b51) (neg2 b19)
  have b15 : v 15 := u3x2 h.g10.c1429 (neg2 b212) (neg2 b105)
  have b16 : ¬ v 16 := u4x1 h.g2.c295 (neg2 b15) (neg2 b43) (neg2 b44)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b110 : ¬ v 110 := u3x1 h.g10.c1430 (neg2 b212) b16
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3818 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected z)
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b254 : ¬ v 254 := u1x0 (d3767 v h) 
  have b256 : ¬ v 256 := u1x0 (d3735 v h) 
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b95 : v 95 := u2x0 (d3810 v h) (neg2 b178)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b29 : ¬ v 29 := u2x0 (d3813 v h) (neg2 b178)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b160 : ¬ v 160 := u2x0 (d3815 v h) (neg2 b178)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b192 : ¬ v 192 := u4x2 h.g13.c2119 (neg2 b95) (neg2 b103) (neg2 b199)
  have b193 : ¬ v 193 := u4x2 h.g13.c2120 (neg2 b95) (neg2 b103) (neg2 b199)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b88 : v 88 := u2x0 (d3817 v h) (neg2 b178)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b47 : v 47 := u3x2 h.g13.c1844 (neg2 b255) (neg2 b56)
  have b45 : v 45 := u3x2 h.g13.c1842 (neg2 b255) (neg2 b54)
  exact u4x4 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b45) (neg2 b47)

theorem d3819 (v : Nat → Prop) (h : Inputs v) : v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : ¬ v 179 := fun z => rejected z
  have b178 : ¬ v 178 := u1x0 (d3818 v h) 
  have b177 : ¬ v 177 := u1x0 (d3741 v h) 
  have b176 : ¬ v 176 := u1x0 (d3740 v h) 
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d3820 (v : Nat → Prop) (h : Inputs v) : v 140 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : ¬ v 140 := fun z => rejected z
  have b179 : v 179 := u1x0 (d3819 v h) 
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d3821 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : v 188 := Classical.byContradiction (fun z => rejected z)
  have b179 : v 179 := u1x0 (d3819 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b90 : v 90 := u1x0 (d3780 v h) 
  exact u4x4 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179) (neg2 b188)

theorem d3825 (v : Nat → Prop) (h : Inputs v) : v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected z
  have b188 : ¬ v 188 := u1x0 (d3821 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b186 : ¬ v 186 := u1x0 (d3743 v h) 
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3827 (v : Nat → Prop) (h : Inputs v) : v 145 := by
  apply Classical.byContradiction
  intro rejected
  have b145 : ¬ v 145 := fun z => rejected z
  have b189 : v 189 := u1x0 (d3825 v h) 
  exact u2x2 h.g8.c1181 (neg2 b189) b145

theorem d3828 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 160 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b179 : v 179 := u1x0 (d3819 v h) 
  have b189 : v 189 := u1x0 (d3825 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b10 : v 10 := u3x2 h.g8.c1185 (neg2 b189) (neg2 b160)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  exact u4x4 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d3829 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected z)
  have b140 : v 140 := u1x0 (d3820 v h) 
  have b179 : v 179 := u1x0 (d3819 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b163 : ¬ v 163 := u1x0 (d3803 v h) 
  have b145 : v 145 := u1x0 (d3827 v h) 
  have b147 : ¬ v 147 := u1x0 (d3784 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b2 : v 2 := u1x0 (d3785 v h) 
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b30 : v 30 := u3x2 h.g9.c1318 (neg2 b201) (neg2 b145)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b74 : ¬ v 74 := u5x0 (d3175 v h) (neg2 b29) (neg2 b30) (neg2 b90) (neg2 b60)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b148 : ¬ v 148 := u3x0 h.g6.c931 (neg2 b78) b23
  have b197 : ¬ v 197 := u3x0 h.g9.c1273 (neg2 b145) b23
  have b217 : ¬ v 217 := u3x0 h.g10.c1474 (neg2 b145) b23
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b94 : ¬ v 94 := u2x0 (d3828 v h) (neg2 b160)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b87 : v 87 := u6x4 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b217
  have b40 : v 40 := u3x2 h.g7.c1033 (neg2 b164) (neg2 b87)
  have b37 : v 37 := u3x2 h.g6.c940 (neg2 b149) (neg2 b87)
  exact u4x4 h.g0.c93 (neg2 b2) (neg2 b9) (neg2 b37) (neg2 b40)

theorem d3831 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 149 ∨ ¬ v 154 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : v 2 := u1x0 (d3785 v h) 
  have b37 : v 37 := u3x2 h.g6.c940 (neg2 b149) (neg2 b87)
  have b38 : v 38 := u3x2 h.g7.c971 (neg2 b154) (neg2 b87)
  exact u4x4 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b37) (neg2 b38)

theorem d3832 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b179 : v 179 := u1x0 (d3819 v h) 
  have b145 : v 145 := u1x0 (d3827 v h) 
  have b2 : v 2 := u1x0 (d3785 v h) 
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b123 : ¬ v 123 := u1x0 (d3800 v h) 
  have b128 : ¬ v 128 := u1x0 (d3801 v h) 
  have b194 : ¬ v 194 := u1x0 (d3747 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  have b201 : ¬ v 201 := u1x0 (d3829 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b218 : ¬ v 218 := u1x0 (d3756 v h) 
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b191 : ¬ v 191 := u4x3 h.g13.c1902 (neg2 b60) (neg2 b94) (neg2 b179)
  have b192 : ¬ v 192 := u4x3 h.g13.c1903 (neg2 b60) (neg2 b94) (neg2 b179)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b197 : ¬ v 197 := u5x0 (d2193 v h) (neg2 b145) (neg2 b5) (neg2 b150) (neg2 b2)
  have b221 : ¬ v 221 := u5x0 (d2195 v h) (neg2 b145) (neg2 b5) (neg2 b150) (neg2 b2)
  have b124 : ¬ v 124 := u2x0 h.g5.c768 b87
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b220 : ¬ v 220 := u2x0 h.g11.c1502 b130
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b219 : v 219 := u5x2 h.g11.c1479 (neg2 b79) b218 b220 b221
  exact u3x3 (d3805 v h) (neg2 b219) (neg2 b195) (neg2 b199)

theorem d3833 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b2 : v 2 := u1x0 (d3785 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b140 : v 140 := u1x0 (d3820 v h) 
  have b142 : ¬ v 142 := u1x0 (d3769 v h) 
  have b145 : v 145 := u1x0 (d3827 v h) 
  have b147 : ¬ v 147 := u1x0 (d3784 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b87 : v 87 := u2x0 (d3832 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b148 : ¬ v 148 := u3x0 h.g6.c932 (neg2 b79) b30
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b36 : v 36 := u3x2 h.g6.c909 (neg2 b144) (neg2 b87)
  have b37 : v 37 := u3x2 h.g6.c940 (neg2 b149) (neg2 b87)
  exact u4x4 (d3202 v h) (neg2 b70) (neg2 b37) (neg2 b60) (neg2 b36)

theorem d3834 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b179 : v 179 := u1x0 (d3819 v h) 
  have b90 : v 90 := u1x0 (d3780 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b190 : ¬ v 190 := u1x0 (d3745 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  have b3 : v 3 := u1x0 (d3788 v h) 
  have b145 : v 145 := u1x0 (d3827 v h) 
  have b147 : ¬ v 147 := u1x0 (d3784 v h) 
  have b140 : v 140 := u1x0 (d3820 v h) 
  have b142 : ¬ v 142 := u1x0 (d3769 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b191 : ¬ v 191 := u4x3 h.g13.c1902 (neg2 b60) (neg2 b94) (neg2 b179)
  have b192 : ¬ v 192 := u4x3 h.g13.c1903 (neg2 b60) (neg2 b94) (neg2 b179)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b87 : v 87 := u2x0 (d3832 v h) (neg2 b94)
  have b31 : ¬ v 31 := u2x0 (d3833 v h) (neg2 b94)
  have b153 : ¬ v 153 := u3x0 h.g7.c963 (neg2 b79) b31
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b38 : v 38 := u3x2 h.g7.c971 (neg2 b154) (neg2 b87)
  have b149 : ¬ v 149 := u4x1 (d3831 v h) (neg2 b87) (neg2 b154) (neg2 b5)
  have b36 : ¬ v 36 := u4x2 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b38)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b144 : ¬ v 144 := u3x0 h.g6.c909 (neg2 b87) b36
  have b23 : v 23 := u3x2 h.g6.c931 (neg2 b148) (neg2 b78)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b22 : ¬ v 22 := u4x2 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b23)
  exact u3x3 h.g6.c900 (neg2 b143) (neg2 b78) b22

theorem d3835 (v : Nat → Prop) (h : Inputs v) : v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected z
  have b94 : ¬ v 94 := u1x0 (d3834 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  exact u3x3 (d2455 v h) b95 b96 b94

theorem d3836 (v : Nat → Prop) (h : Inputs v) : v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected z
  have b95 : v 95 := u1x0 (d3835 v h) 
  exact u2x2 h.g4.c548 (neg2 b95) b77

theorem d3838 (v : Nat → Prop) (h : Inputs v) : v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected z
  have b95 : v 95 := u1x0 (d3835 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  exact u3x3 h.g4.c551 (neg2 b95) (neg2 b78) b24

theorem d3839 (v : Nat → Prop) (h : Inputs v) : v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected z
  have b95 : v 95 := u1x0 (d3835 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  exact u3x3 h.g4.c552 (neg2 b95) (neg2 b79) b31

theorem d3840 (v : Nat → Prop) (h : Inputs v) : v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected z
  have b77 : v 77 := u1x0 (d3836 v h) 
  have b99 : v 99 := u1x0 (d3771 v h) 
  exact u3x3 h.g4.c591 (neg2 b99) (neg2 b77) b18

theorem d3841 (v : Nat → Prop) (h : Inputs v) : v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected z
  have b77 : v 77 := u1x0 (d3836 v h) 
  have b103 : v 103 := u1x0 (d3772 v h) 
  exact u3x3 h.g4.c631 (neg2 b103) (neg2 b77) b19

theorem d3844 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected z)
  have b24 : v 24 := u1x0 (d3838 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b31 : v 31 := u1x0 (d3839 v h) 
  exact u4x4 h.g2.c327 (neg2 b24) (neg2 b25) (neg2 b31) (neg2 b32)

theorem d3846 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected z)
  have b19 : v 19 := u1x0 (d3841 v h) 
  have b80 : ¬ v 80 := u1x0 (d3796 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b201 : ¬ v 201 := u1x0 (d3829 v h) 
  exact u5x5 (d3196 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)

theorem d3851 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected z)
  have b18 : v 18 := u1x0 (d3840 v h) 
  have b32 : v 32 := u1x0 (d3779 v h) 
  have b24 : v 24 := u1x0 (d3838 v h) 
  have b31 : v 31 := u1x0 (d3839 v h) 
  have b77 : v 77 := u1x0 (d3836 v h) 
  have b140 : v 140 := u1x0 (d3820 v h) 
  have b142 : ¬ v 142 := u1x0 (d3769 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b25 : ¬ v 25 := u1x0 (d3844 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  have b36 : ¬ v 36 := u1x0 (d3846 v h) 
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b217 : ¬ v 217 := u3x0 h.g10.c1473 (neg2 b140) b22
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b87 : v 87 := u6x4 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b217
  exact u3x3 h.g6.c909 (neg2 b144) (neg2 b87) b36

theorem d3853 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 := by
  apply Classical.byContradiction
  intro rejected
  have b143 : v 143 := Classical.byContradiction (fun z => rejected z)
  have b29 : ¬ v 29 := u1x0 (d3851 v h) 
  have b79 : v 79 := u1x0 (d3776 v h) 
  exact u3x3 h.g6.c901 (neg2 b143) (neg2 b79) b29

theorem d3855 (v : Nat → Prop) (h : Inputs v) : v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected z
  have b29 : ¬ v 29 := u1x0 (d3851 v h) 
  have b78 : v 78 := u1x0 (d3773 v h) 
  have b25 : ¬ v 25 := u1x0 (d3844 v h) 
  have b140 : v 140 := u1x0 (d3820 v h) 
  have b143 : ¬ v 143 := u1x0 (d3853 v h) 
  have b19 : v 19 := u1x0 (d3841 v h) 
  have b80 : ¬ v 80 := u1x0 (d3796 v h) 
  have b142 : ¬ v 142 := u1x0 (d3769 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  have b69 : v 69 := u1x0 (d3781 v h) 
  exact u11x11 (d3241 v h) (neg2 b140) b25 b22 b143 b142 (neg2 b69) b29 b80 (neg2 b78) (neg2 b60) (neg2 b19)

theorem d3856 (v : Nat → Prop) (h : Inputs v) : v 144 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : ¬ v 144 := fun z => rejected z
  have b143 : ¬ v 143 := u1x0 (d3853 v h) 
  have b142 : ¬ v 142 := u1x0 (d3769 v h) 
  have b140 : v 140 := u1x0 (d3820 v h) 
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d3859 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected z)
  have b22 : v 22 := u1x0 (d3855 v h) 
  have b26 : v 26 := u1x0 (d3778 v h) 
  have b19 : v 19 := u1x0 (d3841 v h) 
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b22) (neg2 b26)

theorem d3860 (v : Nat → Prop) (h : Inputs v) : v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected z
  have b144 : v 144 := u1x0 (d3856 v h) 
  exact u2x2 h.g6.c903 (neg2 b144) b88

theorem d3862 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected z)
  have b144 : v 144 := u1x0 (d3856 v h) 
  have b36 : ¬ v 36 := u1x0 (d3846 v h) 
  exact u3x3 h.g6.c909 (neg2 b144) (neg2 b87) b36

theorem d3872 (v : Nat → Prop) (h : Inputs v) : v 255 := by
  apply Classical.byContradiction
  intro rejected
  have b255 : ¬ v 255 := fun z => rejected z
  have b88 : v 88 := u1x0 (d3860 v h) 
  have b256 : ¬ v 256 := u1x0 (d3735 v h) 
  have b254 : ¬ v 254 := u1x0 (d3767 v h) 
  exact u4x4 (d2475 v h) (neg2 b88) b255 b256 b254

theorem d3877 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 := by
  apply Classical.byContradiction
  intro rejected
  have b129 : v 129 := Classical.byContradiction (fun z => rejected z)
  have b87 : ¬ v 87 := u1x0 (d3862 v h) 
  exact u2x2 h.g6.c799 (neg2 b129) b87

theorem d3881 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected z)
  have b255 : v 255 := u1x0 (d3872 v h) 
  have b15 : ¬ v 15 := u1x0 (d3859 v h) 
  have b140 : v 140 := u1x0 (d3820 v h) 
  have b88 : v 88 := u1x0 (d3860 v h) 
  have b104 : ¬ v 104 := u1x0 (d3727 v h) 
  have b96 : ¬ v 96 := u1x0 (d3775 v h) 
  have b118 : ¬ v 118 := u1x0 (d3799 v h) 
  have b60 : v 60 := u1x0 (d3736 v h) 
  exact u9x9 (d3186 v h) b15 (neg2 b47) (neg2 b255) (neg2 b88) (neg2 b140) b104 b96 b118 (neg2 b60)

theorem d3886 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 := by
  apply Classical.byContradiction
  intro rejected
  have b125 : v 125 := Classical.byContradiction (fun z => rejected z)
  have b129 : ¬ v 129 := u1x0 (d3877 v h) 
  have b128 : ¬ v 128 := u1x0 (d3801 v h) 
  exact u3x3 (d3074 v h) (neg2 b125) b129 b128

theorem d3891 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected z)
  have b47 : ¬ v 47 := u1x0 (d3881 v h) 
  have b255 : v 255 := u1x0 (d3872 v h) 
  exact u3x3 h.g13.c1844 (neg2 b255) (neg2 b56) b47

theorem d3894 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected z)
  have b125 : ¬ v 125 := u1x0 (d3886 v h) 
  exact u2x2 h.g9.c1309 (neg2 b200) b125

theorem d3904 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected z)
  have b56 : ¬ v 56 := u1x0 (d3891 v h) 
  exact u2x2 h.g9.c1301 (neg2 b199) b56

theorem d3906 (v : Nat → Prop) (h : Inputs v) : False := by
  have b199 : ¬ v 199 := u1x0 (d3904 v h) 
  have b200 : ¬ v 200 := u1x0 (d3894 v h) 
  have b201 : ¬ v 201 := u1x0 (d3829 v h) 
  have b198 : ¬ v 198 := u1x0 (d3749 v h) 
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem propositionalConflict (v : Nat → Prop) (h : Inputs v) : False := d3906 v h
end Cached8101.FiveSquare
