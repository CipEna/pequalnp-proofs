import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup22

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d12929 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ ¬ v 64 ∨ v 35 ∨ ¬ v 475 ∨ v 34 ∨ v 543 ∨ v 411 ∨ v 547 ∨ v 443 ∨ ¬ v 3 ∨ v 4 ∨ v 19 ∨ ¬ v 17 ∨ v 207 ∨ ¬ v 6 ∨ ¬ v 137 ∨ ¬ v 172 ∨ v 188 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b377 : ¬ v 377 := u3x1 h.g27.c2420 (neg2 b475) b27
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b444 : ¬ v 444 := u8x0 (d12928 v h) b413 (neg2 b64) b411 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b94 : ¬ v 94 := u11x2 (d12879 v h) (neg2 b475) b443 b444 b340 b292 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b60)
  have b414 : ¬ v 414 := u16x0 (d11795 v h) b544 b612 (neg2 b102) b443 b548 b543 b547 b444 b34 b4 (neg2 b3) (neg2 b17) (neg2 b137) b19 (neg2 b172)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b30 : ¬ v 30 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b25)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d12930 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 35 ∨ ¬ v 475 ∨ v 34 ∨ v 543 ∨ v 443 ∨ v 20 ∨ ¬ v 3 ∨ v 4 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b444 : ¬ v 444 := u4x3 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b413)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b94 : ¬ v 94 := u11x2 (d12879 v h) (neg2 b475) b443 b444 b340 b292 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b60)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  exact u2x2 h.g12.c1097 (neg2 b224) b24

theorem d12931 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 548 ∨ v 612 ∨ ¬ v 102 ∨ v 34 ∨ v 443 ∨ v 543 ∨ v 547 ∨ v 19 ∨ v 544 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 137 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b444 : v 444 := u16x8 (d11795 v h) (neg2 b414) b544 b612 (neg2 b102) b443 b548 b543 b547 b34 b4 (neg2 b3) (neg2 b17) (neg2 b137) b19 (neg2 b172)
  exact u4x4 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b414) (neg2 b444)

theorem d12932 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 475 ∨ v 34 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b377 : ¬ v 377 := u3x1 h.g27.c2420 (neg2 b475) b27
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b414 : ¬ v 414 := u15x0 (d12931 v h) b548 b612 (neg2 b102) b34 b443 b543 b547 b19 b544 b4 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b413 : ¬ v 413 := u16x0 (d12930 v h) b35 (neg2 b475) b34 b543 b443 b20 (neg2 b3) b4 b19 (neg2 b17) (neg2 b6) (neg2 b137) (neg2 b172) (neg2 b102) (neg2 b60)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b64 : ¬ v 64 := u21x1 (d12929 v h) b413 b35 (neg2 b475) b34 b543 b411 b547 b443 (neg2 b3) b4 b19 (neg2 b17) b207 (neg2 b6) (neg2 b137) (neg2 b172) b188 (neg2 b102) (neg2 b60) b206
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  exact u5x5 (d10303 v h) b11 (neg2 b380) b374 b375 b373

theorem d12933 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 34 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b36 : ¬ v 36 := u9x0 (d12932 v h) (neg2 b475) b34 (neg2 b378) (neg2 b7) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b259 : v 259 := u13x4 (d12510 v h) b81 (neg2 b3) (neg2 b6) (neg2 b5) b88 (neg2 b17) b95 (neg2 b2) b258 (neg2 b18) (neg2 b60) b247
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b100 : ¬ v 100 := u2x1 h.g14.c1234 (neg2 b259)
  have b31 : v 31 := u3x2 h.g27.c2423 (neg2 b475) (neg2 b381)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b30 : ¬ v 30 := u4x0 h.g5.c446 (neg2 b31) (neg2 b38) (neg2 b39)
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  exact u2x2 h.g11.c953 (neg2 b187) b30

theorem d12934 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 546 ∨ v 413 ∨ v 445 ∨ v 411 ∨ v 443 ∨ ¬ v 3 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 137 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b444 : ¬ v 444 := u8x0 (d12928 v h) b413 (neg2 b64) b411 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  exact u10x10 (d11694 v h) (neg2 b546) b411 b443 (neg2 b64) b444 b413 b445 b4 (neg2 b3) (neg2 b17)

theorem d12935 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b7 : v 7 := u6x0 (d12922 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b34 : ¬ v 34 := u8x0 (d12925 v h) b509 (neg2 b378) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b475 : ¬ v 475 := u8x0 (d12933 v h) b34 (neg2 b378) (neg2 b7) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u17x1 (d12927 v h) b475 b612 b508 b509 (neg2 b378) b8 b20 (neg2 b7) b476 b544 b4 b373 (neg2 b86) (neg2 b137) (neg2 b102) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b64 : ¬ v 64 := u11x0 (d12934 v h) (neg2 b546) b413 b445 b411 b443 (neg2 b3) b4 (neg2 b17) (neg2 b137) (neg2 b172)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b11 : v 11 := u7x2 (d11073 v h) b414 b413 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b574 : ¬ v 574 := u3x0 h.g34.c3038 (neg2 b353) b12
  have b92 : ¬ v 92 := u6x5 (d10193 v h) b8 (neg2 b293) b574 b572 b571
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b36 : ¬ v 36 := u4x2 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b38)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u6x6 (d11784 v h) (neg2 b614) (neg2 b546) (neg2 b347) b507 b508 b509

theorem d12936 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 477 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b509 : v 509 := u7x0 (d12935 v h) (neg2 b378) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b7 : v 7 := u6x0 (d12922 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b475 : ¬ v 475 := u18x0 (d12924 v h) b340 b292 b95 b36 (neg2 b34) b443 b227 (neg2 b3) b252 (neg2 b6) b373 (neg2 b2) (neg2 b172) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b61 : v 61 := u5x0 (d9932 v h) (neg2 b378) b20 b457 b458
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  exact u6x6 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547 b550

theorem d12937 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : v 509 := u7x0 (d12935 v h) (neg2 b378) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b7 : v 7 := u6x0 (d12922 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b34 : ¬ v 34 := u8x0 (d12936 v h) b477 (neg2 b378) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b475 : ¬ v 475 := u8x0 (d12933 v h) b34 (neg2 b378) (neg2 b7) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b64 : ¬ v 64 := u10x0 (d12926 v h) (neg2 b305) b413 b414 (neg2 b341) b411 b443 b20 (neg2 b3) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  exact u6x6 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547 b550

theorem d12938 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b7 : v 7 := u6x0 (d12922 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b509 : v 509 := u7x0 (d12935 v h) (neg2 b378) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u7x0 (d12937 v h) (neg2 b378) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b64 : ¬ v 64 := u11x0 (d12934 v h) (neg2 b546) b413 b445 b411 b443 (neg2 b3) b4 (neg2 b17) (neg2 b137) (neg2 b172)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b11 : v 11 := u7x2 (d11073 v h) b414 b413 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b38 : v 38 := u3x2 h.g39.c3458 (neg2 b614) (neg2 b353)
  exact u4x4 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36) (neg2 b38)

theorem d12939 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 341 ∨ v 509 ∨ ¬ v 62 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  exact u5x5 (d10124 v h) b36 (neg2 b341) b509 b508 b507

theorem d12940 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 36 ∨ v 286 ∨ v 612 ∨ ¬ v 341 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u6x0 (d12922 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b378 : ¬ v 378 := u6x0 (d12938 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b547 : v 547 := u8x6 (d9525 v h) b20 (neg2 b86) (neg2 b62) b476 b443 b19 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b413 : v 413 := u7x1 (d11073 v h) b414 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b291 : v 291 := u5x1 (d10698 v h) (neg2 b61) b89 b292 (neg2 b287)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b95 : ¬ v 95 := u3x1 h.g16.c1414 (neg2 b291) b35
  have b285 : v 285 := u6x1 (d12178 v h) (neg2 b281) b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b50 : v 50 := u3x2 h.g15.c1370 (neg2 b285) (neg2 b97)
  exact u8x8 (d11442 v h) (neg2 b50) b592 (neg2 b2) (neg2 b97) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b17)

theorem d12941 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 477 ∨ v 509 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b7 : v 7 := u6x0 (d12922 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b378 : ¬ v 378 := u6x0 (d12938 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b34 : ¬ v 34 := u8x0 (d12939 v h) (neg2 b341) b509 (neg2 b62) (neg2 b7) (neg2 b17) (neg2 b2) (neg2 b18)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b443 : v 443 := u10x0 (d12940 v h) (neg2 b36) b286 b612 (neg2 b341) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b380 : ¬ v 380 := u7x6 (d11073 v h) b414 b413 b11 (neg2 b137) b373 (neg2 b69)
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  exact u11x11 (d11753 v h) (neg2 b317) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)

theorem d12942 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 509 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : ¬ v 378 := u6x0 (d12938 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b7 : v 7 := u6x0 (d12922 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b34 : ¬ v 34 := u8x0 (d12939 v h) (neg2 b341) b509 (neg2 b62) (neg2 b7) (neg2 b17) (neg2 b2) (neg2 b18)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b36 : ¬ v 36 := u8x0 (d12941 v h) b477 b509 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b507 : v 507 := u5x4 (d10124 v h) b36 (neg2 b341) b509 b508
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b376 : ¬ v 376 := u4x2 (d11452 v h) (neg2 b507) (neg2 b18) (neg2 b17)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  exact u5x5 (d9911 v h) (neg2 b62) b376 b8 b426 b425

theorem d12943 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 293 ∨ v 509 ∨ v 81 ∨ v 80 ∨ ¬ v 62 ∨ ¬ v 7 ∨ v 252 ∨ ¬ v 17 ∨ v 257 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 75 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b414 : ¬ v 414 := u5x2 (d12463 v h) b508 b507 b509 (neg2 b614)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  exact u5x5 (d10302 v h) b13 (neg2 b381) b374 b375 b373

theorem d12944 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 38 ∨ ¬ v 36 ∨ v 508 ∨ ¬ v 293 ∨ v 509 ∨ v 475 ∨ v 79 ∨ ¬ v 62 ∨ v 20 ∨ ¬ v 7 ∨ v 476 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 86 ∨ v 203 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b604 : ¬ v 604 := u3x0 h.g38.c3358 (neg2 b62) b20
  have b547 : v 547 := u8x6 (d9525 v h) b20 (neg2 b86) (neg2 b62) b476 b443 b19 b475
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  have b606 : ¬ v 606 := u3x0 h.g38.c3373 (neg2 b335) b19
  have b507 : v 507 := u5x4 (d10121 v h) b35 (neg2 b335) b509 b508
  have b22 : ¬ v 22 := u4x2 (d11634 v h) (neg2 b507) (neg2 b380) (neg2 b17)
  have b458 : v 458 := u5x4 (d9935 v h) (neg2 b62) b377 b20 b457
  have b603 : ¬ v 603 := u3x0 h.g38.c3351 (neg2 b380) b22
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b100 : ¬ v 100 := u6x2 (d10258 v h) (neg2 b293) b20 b604 b603 b606
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b52)
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b202 : v 202 := u6x4 (d9852 v h) b79 (neg2 b77) b203 b204 b51
  exact u2x2 h.g11.c995 (neg2 b202) b54

theorem d12945 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 508 ∨ ¬ v 293 ∨ v 509 ∨ v 475 ∨ v 79 ∨ ¬ v 62 ∨ ¬ v 7 ∨ v 476 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 172 ∨ v 193 ∨ v 203 ∨ ¬ v 18 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b443 : v 443 := u18x0 (d12944 v h) (neg2 b38) (neg2 b36) b508 (neg2 b293) b509 b475 b79 (neg2 b62) b20 (neg2 b7) b476 b19 (neg2 b17) (neg2 b5) (neg2 b86) b203 (neg2 b77)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b414 : ¬ v 414 := u4x2 h.g41.c3721 (neg2 b137) (neg2 b172) (neg2 b443)
  have b21 : v 21 := u11x1 (d11718 v h) (neg2 b443) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b380 : ¬ v 380 := u7x6 (d11073 v h) b414 b413 b11 (neg2 b137) b373 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  exact u6x6 (d10136 v h) b8 (neg2 b293) b546 b544 b543 (neg2 b85)

theorem d12946 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b378 : ¬ v 378 := u6x0 (d12938 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b7 : v 7 := u6x0 (d12922 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b477 : v 477 := u7x0 (d12942 v h) b509 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b34 : ¬ v 34 := u19x0 (d12943 v h) (neg2 b293) b509 b81 b80 (neg2 b62) (neg2 b7) b252 (neg2 b17) b257 (neg2 b6) b373 (neg2 b5) (neg2 b2) (neg2 b137) (neg2 b18) (neg2 b102) (neg2 b75) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b36 : ¬ v 36 := u20x0 (d12945 v h) b508 (neg2 b293) b509 b475 b79 (neg2 b62) (neg2 b7) b476 (neg2 b6) b373 (neg2 b2) (neg2 b137) (neg2 b172) b193 b203 (neg2 b18) b194 (neg2 b60) (neg2 b69)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b297 : v 297 := u6x4 (d10028 v h) b89 b298 b295 (neg2 b293) b294
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b96 : v 96 := u2x1 h.g16.c1454 (neg2 b297)
  have b28 : v 28 := u3x2 h.g16.c1458 (neg2 b297) (neg2 b94)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  have b48 : v 48 := u3x2 h.g22.c2014 (neg2 b369) (neg2 b96)
  have b32 : v 32 := u3x2 h.g22.c2012 (neg2 b369) (neg2 b94)
  exact u4x4 h.g5.c470 (neg2 b28) (neg2 b32) (neg2 b44) (neg2 b48)

theorem d12947 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 375 ∨ ¬ v 509 ∨ v 81 ∨ v 80 ∨ ¬ v 7 ∨ v 227 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 17 ∨ v 257 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 75 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  exact u5x5 (d10302 v h) b13 (neg2 b381) b374 b375 b373

theorem d12948 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 509 ∨ v 475 ∨ v 81 ∨ v 80 ∨ ¬ v 62 ∨ ¬ v 7 ∨ v 476 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b34 : ¬ v 34 := u19x0 (d12947 v h) b375 (neg2 b509) b81 b80 (neg2 b7) b227 (neg2 b3) b252 (neg2 b17) b257 (neg2 b6) b373 (neg2 b5) (neg2 b2) (neg2 b18) b229 (neg2 b75) (neg2 b69)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b443 : v 443 := u15x0 (d12900 v h) (neg2 b305) b375 (neg2 b341) b444 b20 b374 b475 (neg2 b62) b476 b19 b373 (neg2 b86) (neg2 b2) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  exact u11x11 (d11718 v h) (neg2 b443) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)

theorem d12949 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b7 : v 7 := u6x0 (d12922 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b378 : ¬ v 378 := u6x0 (d12938 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b509 : v 509 := u6x0 (d12946 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b341 : ¬ v 341 := u17x0 (d12948 v h) (neg2 b509) b475 b81 b80 (neg2 b62) (neg2 b7) b476 (neg2 b6) b373 (neg2 b2) (neg2 b137) (neg2 b172) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b443 : v 443 := u4x2 (d10342 v h) b335 b445 b444
  have b380 : ¬ v 380 := u7x6 (d11073 v h) b414 b413 b11 (neg2 b137) b373 (neg2 b69)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b21 : v 21 := u11x1 (d11718 v h) (neg2 b443) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b547 : ¬ v 547 := u2x0 h.g31.c2744 b380
  have b24 : ¬ v 24 := u4x2 (d10459 v h) b381 (neg2 b21) (neg2 b172)
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  exact u3x3 h.g32.c2783 (neg2 b550) (neg2 b365) b24

theorem d12950 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 20 ∨ v 7 ∨ v 80 ∨ v 222 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 60 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d12951 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 7 ∨ v 25 ∨ ¬ v 26 ∨ ¬ v 476 ∨ ¬ v 2 ∨ v 1 ∨ ¬ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : v 223 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b580 : v 580 := u8x0 (d7648 v h) b7 (neg2 b84) b25 b31 b13 (neg2 b94) b1
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  exact u2x2 h.g35.c3097 (neg2 b580) b65

theorem d12952 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 223 ∨ v 7 ∨ ¬ v 476 ∨ ¬ v 17 ∨ v 222 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b101 : v 101 := u9x0 (d12950 v h) b20 b7 b80 b222 (neg2 b2) (neg2 b18) (neg2 b60) b212
  exact u11x11 (d12767 v h) (neg2 b17) (neg2 b26) (neg2 b476) b540 (neg2 b101) (neg2 b2) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)

theorem d12953 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 580 ∨ ¬ v 20 ∨ v 7 ∨ v 25 ∨ ¬ v 26 ∨ v 80 ∨ v 227 ∨ v 207 ∨ ¬ v 2 ∨ v 1 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 75 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  exact u8x8 (d7648 v h) b580 b7 (neg2 b84) b25 b31 b13 (neg2 b94) b1

theorem d12954 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 543 ∨ ¬ v 378 ∨ v 509 ∨ v 612 ∨ v 508 ∨ v 34 ∨ v 7 ∨ v 544 ∨ v 4 ∨ ¬ v 137 ∨ v 59 ∨ ¬ v 102 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b614 : ¬ v 614 := u13x4 (d12215 v h) b59 (neg2 b347) (neg2 b137) b414 b543 b544 b4 (neg2 b378) b7 b33 b508 (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u5x5 (d10278 v h) (neg2 b281) b34 b614 b612 (neg2 b102)

theorem d12955 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b476 : v 476 := u5x0 (d12949 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : ¬ v 223 := u9x0 (d12951 v h) b7 b25 (neg2 b26) (neg2 b476) (neg2 b2) b1 (neg2 b18) (neg2 b84)
  have b20 : v 20 := u10x0 (d12952 v h) b223 b7 (neg2 b476) (neg2 b17) b222 (neg2 b2) (neg2 b18) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b34 : ¬ v 34 := u15x0 (d12953 v h) b580 (neg2 b20) b7 b25 (neg2 b26) b80 b227 b207 (neg2 b2) b1 (neg2 b18) b229 (neg2 b75) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b33 : v 33 := u14x0 (d12954 v h) b543 (neg2 b378) b509 b612 b508 b34 b7 b544 b4 (neg2 b137) b59 (neg2 b102) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b79 : ¬ v 79 := u9x0 (d10521 v h) b336 (neg2 b86) b19 b340 b292 b288 b291 b339
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b12 : v 12 := u14x3 (d11790 v h) (neg2 b413) b612 b544 (neg2 b102) b543 b34 (neg2 b5) b4 b540 b539 (neg2 b6) (neg2 b85) (neg2 b84)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33) (neg2 b38)

theorem d12956 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 347 ∨ ¬ v 476 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d12957 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b476 : v 476 := u5x0 (d12949 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : ¬ v 223 := u9x0 (d12951 v h) b7 b25 (neg2 b26) (neg2 b476) (neg2 b2) b1 (neg2 b18) (neg2 b84)
  have b20 : v 20 := u10x0 (d12952 v h) b223 b7 (neg2 b476) (neg2 b17) b222 (neg2 b2) (neg2 b18) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b34 : ¬ v 34 := u15x0 (d12953 v h) b580 (neg2 b20) b7 b25 (neg2 b26) b80 b227 b207 (neg2 b2) b1 (neg2 b18) b229 (neg2 b75) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b588 : ¬ v 588 := u5x0 (d12372 v h) (neg2 b62) (neg2 b20) (neg2 b18) (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b299 : ¬ v 299 := u9x1 (d11690 v h) (neg2 b347) b540 b539 (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b86) b19
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b63 : ¬ v 63 := u10x0 (d12956 v h) (neg2 b347) (neg2 b476) (neg2 b6) (neg2 b2) (neg2 b137) (neg2 b172) (neg2 b18) (neg2 b60) (neg2 b69)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b376 : ¬ v 376 := u5x1 (d9977 v h) (neg2 b60) b34 b517 b518
  have b425 : v 425 := u5x4 (d9911 v h) (neg2 b62) b376 b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b40 : v 40 := u7x2 (d8780 v h) (neg2 b281) b507 b34 b612 b508 (neg2 b102)
  have b37 : v 37 := u7x1 (d12167 v h) (neg2 b281) b34 b507 (neg2 b102) b508 b612
  have b285 : v 285 := u6x1 (d12178 v h) (neg2 b281) b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b587 : ¬ v 587 := u2x0 (d8460 v h) b41
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b96 : ¬ v 96 := u7x2 (d11529 v h) b587 b588 (neg2 b40) (neg2 b37) (neg2 b365) (neg2 b347)
  exact u2x2 h.g15.c1364 (neg2 b285) b96

theorem d12958 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 7 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b476 : v 476 := u5x0 (d12949 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b223 : ¬ v 223 := u9x0 (d12951 v h) b7 b25 (neg2 b26) (neg2 b476) (neg2 b2) b1 (neg2 b18) (neg2 b84)
  have b20 : v 20 := u10x0 (d12952 v h) b223 b7 (neg2 b476) (neg2 b17) b222 (neg2 b2) (neg2 b18) (neg2 b60) (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b378 : ¬ v 378 := u7x0 (d12955 v h) b509 b7 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b33 : v 33 := u7x0 (d12957 v h) b509 b7 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b443 : v 443 := u12x4 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 (neg2 b86) b35 b336 b288 b444 b19 b27
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  exact u3x3 h.g26.c2297 (neg2 b443) (neg2 b381) b23

theorem d12960 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 299 ∨ ¬ v 26 ∨ ¬ v 476 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d12961 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 9 ∨ ¬ v 379 ∨ v 508 ∨ v 540 ∨ v 373 ∨ v 1 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b542 : v 542 := u10x0 (d11597 v h) b508 (neg2 b379) b33 b373 b540 b9 b1 (neg2 b84) b539
  exact u7x7 (d11599 v h) (neg2 b542) b508 (neg2 b379) b373 b9 b1 b507

theorem d12962 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b476 : v 476 := u5x0 (d12949 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b223 : ¬ v 223 := u9x0 (d12951 v h) b7 b25 (neg2 b26) (neg2 b476) (neg2 b2) b1 (neg2 b18) (neg2 b84)
  have b20 : v 20 := u10x0 (d12952 v h) b223 b7 (neg2 b476) (neg2 b17) b222 (neg2 b2) (neg2 b18) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b509 : v 509 := u6x0 (d12958 v h) b7 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b63 : ¬ v 63 := u11x0 (d12960 v h) (neg2 b299) (neg2 b26) (neg2 b476) (neg2 b6) (neg2 b2) (neg2 b137) (neg2 b172) (neg2 b18) (neg2 b73) (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b10 : v 10 := u7x2 (d11693 v h) (neg2 b62) (neg2 b379) b8 (neg2 b299) b4 (neg2 b85)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  exact u3x3 h.g31.c2695 (neg2 b542) (neg2 b323) b1

theorem d12963 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 476 ∨ v 227 ∨ v 222 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b443 : ¬ v 443 := u3x0 h.g26.c2297 (neg2 b381) b23
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  exact u8x8 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 (neg2 b377) b444

theorem d12964 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 507 ∨ v 509 ∨ v 612 ∨ v 508 ∨ v 34 ∨ v 8 ∨ ¬ v 62 ∨ v 544 ∨ v 4 ∨ ¬ v 85 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  exact u6x6 (d11784 v h) (neg2 b614) (neg2 b546) (neg2 b347) b507 b508 b509

theorem d12965 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 337 ∨ v 289 ∨ ¬ v 347 ∨ v 335 ∨ v 35 ∨ v 548 ∨ v 547 ∨ v 444 ∨ v 27 ∨ ¬ v 26 ∨ v 19 ∨ ¬ v 172 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b94 : ¬ v 94 := u12x0 (d6234 v h) (neg2 b102) b289 b337 b443 (neg2 b86) b35 b336 b288 b444 b19 b27
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b550 : v 550 := u6x5 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547
  have b29 : v 29 := u6x1 (d10536 v h) b208 b27 (neg2 b172) b206 b242
  have b21 : v 21 := u3x2 h.g32.c2781 (neg2 b550) (neg2 b347)
  exact u4x4 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d12966 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 509 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b476 : v 476 := u5x0 (d12949 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u5x0 (d12962 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u10x0 (d12963 v h) (neg2 b7) (neg2 b476) b227 b222 (neg2 b5) (neg2 b2) (neg2 b18) (neg2 b102) (neg2 b60)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b63 : ¬ v 63 := u10x0 (d12956 v h) (neg2 b347) (neg2 b476) (neg2 b6) (neg2 b2) (neg2 b137) (neg2 b172) (neg2 b18) (neg2 b60) (neg2 b69)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b378 : ¬ v 378 := u12x0 (d12964 v h) b507 b509 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b443 : v 443 := u17x0 (d12965 v h) b337 b289 (neg2 b347) b335 b35 b548 b547 b444 b27 (neg2 b26) b19 (neg2 b172) (neg2 b18) (neg2 b102) (neg2 b60) b206
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b374 : ¬ v 374 := u4x2 h.g40.c3600 (neg2 b69) (neg2 b172) (neg2 b443)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  exact u8x8 (d11781 v h) (neg2 b411) b374 (neg2 b379) b375 (neg2 b5) (neg2 b6) (neg2 b137) (neg2 b69)

theorem d12967 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b476 : v 476 := u5x0 (d12949 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u5x0 (d12962 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u10x0 (d12963 v h) (neg2 b7) (neg2 b476) b227 b222 (neg2 b5) (neg2 b2) (neg2 b18) (neg2 b102) (neg2 b60)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b35 : v 35 := u6x0 (d12966 v h) b509 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b378 : ¬ v 378 := u12x0 (d12964 v h) b507 b509 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b275 : ¬ v 275 := u6x5 (d10007 v h) b89 b280 b277 b276 b279
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u5x5 (d10302 v h) b13 (neg2 b381) b374 b375 b373

theorem d12968 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b476 : v 476 := u5x0 (d12949 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b7 : v 7 := u5x0 (d12962 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b509 : v 509 := u5x0 (d12967 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b63 : ¬ v 63 := u11x0 (d12960 v h) (neg2 b299) (neg2 b26) (neg2 b476) (neg2 b6) (neg2 b2) (neg2 b137) (neg2 b172) (neg2 b18) (neg2 b73) (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b10 : v 10 := u7x2 (d11693 v h) (neg2 b62) (neg2 b379) b8 (neg2 b299) b4 (neg2 b85)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d12969 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 475 ∨ v 346 ∨ v 298 ∨ v 297 ∨ v 345 ∨ v 476 ∨ v 7 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d12970 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b62 : ¬ v 62 := u10x0 (d12969 v h) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b293 : ¬ v 293 := u11x2 (d12765 v h) b576 b444 b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b79 : ¬ v 79 := u3x1 h.g20.c1815 (neg2 b343) b20
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d12971 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 508 ∨ v 33 ∨ ¬ v 36 ∨ v 544 ∨ v 4 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 62 ∨ v 8 ∨ ¬ v 20 ∨ v 509 ∨ v 7 ∨ v 258 ∨ ¬ v 137 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b414 : ¬ v 414 := u5x2 (d12463 v h) b508 b507 b509 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  exact u20x20 (d12217 v h) (neg2 b347) (neg2 b6) (neg2 b137) b414 (neg2 b614) (neg2 b5) b544 b8 b4 b62 b1 b7 (neg2 b37) b33 b508 (neg2 b36) (neg2 b20) b258 (neg2 b73) (neg2 b69)

theorem d12972 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 614 ∨ v 335 ∨ v 33 ∨ v 35 ∨ v 19 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 137 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b61 : ¬ v 61 := u5x1 (d11437 v h) b35 (neg2 b102) b614 (neg2 b287)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d12973 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 36 ∨ v 35 ∨ ¬ v 34 ∨ v 1 ∨ ¬ v 6 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 476 ∨ v 7 ∨ ¬ v 3 ∨ v 192 ∨ ¬ v 2 ∨ v 194 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b381 : ¬ v 381 := u3x1 h.g26.c2297 (neg2 b443) b23
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b475 : v 475 := u8x1 (d12363 v h) b1 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b27 : v 27 := u3x2 h.g27.c2420 (neg2 b475) (neg2 b377)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d12974 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 443 ∨ v 33 ∨ ¬ v 36 ∨ v 35 ∨ v 544 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 62 ∨ v 8 ∨ ¬ v 20 ∨ v 509 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b614 : ¬ v 614 := u17x0 (d12971 v h) b508 b33 (neg2 b36) b544 b4 (neg2 b6) (neg2 b5) b62 b8 (neg2 b20) b509 b7 b258 (neg2 b137) (neg2 b73) (neg2 b69)
  exact u15x15 (d12972 v h) b443 b614 b335 b33 b35 b19 (neg2 b378) b7 (neg2 b93) b576 b444 (neg2 b137) b18 (neg2 b102) (neg2 b69)

theorem d12975 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 34 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b443 : ¬ v 443 := u16x0 (d12973 v h) (neg2 b36) b35 (neg2 b34) b1 (neg2 b6) (neg2 b378) (neg2 b20) b476 b7 (neg2 b3) b192 (neg2 b2) b194 (neg2 b75) (neg2 b84)
  have b508 : v 508 := u21x0 (d12974 v h) b443 b33 (neg2 b36) b35 b544 b19 (neg2 b6) (neg2 b5) b62 b8 (neg2 b20) b509 b7 (neg2 b93) b576 b444 b18 (neg2 b102) (neg2 b73) (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : ¬ v 335 := u3x1 h.g35.c3076 (neg2 b578) b19
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d12976 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 475 ∨ v 297 ∨ v 507 ∨ v 298 ∨ v 36 ∨ v 544 ∨ v 1 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 543 ∨ v 8 ∨ v 509 ∨ v 476 ∨ v 7 ∨ ¬ v 85 ∨ v 294 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  exact u7x7 (d12746 v h) b9 (neg2 b379) (neg2 b293) b7 b1 (neg2 b347) (neg2 b84)

theorem d12977 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 475 ∨ v 26 ∨ v 544 ∨ v 4 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b341 : ¬ v 341 := u7x2 (d12894 v h) b8 (neg2 b281) (neg2 b378) b544 b4 (neg2 b85)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d12978 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ ¬ v 63 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 411 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b373 : v 373 := u7x4 (d12913 v h) b414 b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d12979 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 544 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 378 ∨ v 8 ∨ v 509 ∨ v 476 ∨ v 7 ∨ v 207 ∨ ¬ v 173 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 102 ∨ v 294 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b508 : v 508 := u18x0 (d12976 v h) b475 b297 b507 b298 b36 b544 b1 (neg2 b6) (neg2 b5) b543 b8 b509 b476 b7 (neg2 b85) b294 (neg2 b84)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b281 : ¬ v 281 := u9x0 (d12977 v h) b475 b26 b544 b4 (neg2 b378) b8 b476 (neg2 b85)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u10x0 (d12978 v h) b413 (neg2 b63) (neg2 b6) (neg2 b5) b411 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b477 : v 477 := u5x2 (d10361 v h) b26 (neg2 b329) b476 b475
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d12980 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 317 ∨ v 410 ∨ v 544 ∨ v 1 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 543 ∨ v 8 ∨ v 7 ∨ ¬ v 85 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  exact u11x11 (d12905 v h) (neg2 b317) b543 b546 b542 b410 b544 (neg2 b6) (neg2 b85) (neg2 b5) b1 (neg2 b84)

theorem d12981 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 379 ∨ ¬ v 347 ∨ v 544 ∨ v 1 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 543 ∨ v 8 ∨ v 7 ∨ ¬ v 85 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b9 : v 9 := u7x0 (d12746 v h) (neg2 b379) (neg2 b293) b7 b1 (neg2 b347) (neg2 b84)
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d12982 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b36 : v 36 := u16x0 (d12979 v h) b544 (neg2 b6) (neg2 b5) (neg2 b378) b8 b509 b476 b7 b207 (neg2 b173) (neg2 b2) (neg2 b137) (neg2 b102) b294 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u12x1 (d12975 v h) (neg2 b36) (neg2 b6) (neg2 b5) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b614 : ¬ v 614 := u17x0 (d12971 v h) b508 b33 (neg2 b36) b544 b4 (neg2 b6) (neg2 b5) b62 b8 (neg2 b20) b509 b7 b258 (neg2 b137) (neg2 b73) (neg2 b69)
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b494 : ¬ v 494 := u2x0 h.g28.c2491 (neg2 b347)
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b63 : ¬ v 63 := u10x2 (d12978 v h) b414 b413 (neg2 b6) (neg2 b5) b411 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b341 : ¬ v 341 := u12x0 (d12980 v h) (neg2 b317) b410 b544 b1 (neg2 b6) (neg2 b5) b543 b8 b7 (neg2 b85) (neg2 b84)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b293 : ¬ v 293 := u12x0 (d12981 v h) (neg2 b379) (neg2 b347) b544 b1 (neg2 b6) (neg2 b5) b543 b8 b7 (neg2 b85) (neg2 b84)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b29 : v 29 := u5x4 (d9960 v h) b62 (neg2 b379) b493 b494
  have b208 : v 208 := u5x3 (d12120 v h) (neg2 b475) (neg2 b173) b206 b207
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  exact u3x3 h.g26.c2295 (neg2 b443) (neg2 b379) b21

theorem d12983 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 544 ∨ v 4 ∨ v 33 ∨ v 508 ∨ v 35 ∨ v 6 ∨ v 543 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ v 444 ∨ ¬ v 137 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b373 : v 373 := u7x4 (d12913 v h) b414 b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b614 : ¬ v 614 := u6x0 (d11784 v h) (neg2 b546) (neg2 b347) b507 b508 b509
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  exact u3x3 h.g39.c3437 (neg2 b612) (neg2 b59) b33

theorem d12984 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 15 ∨ v 81 ∨ v 257 ∨ v 253 ∨ ¬ v 17 ∨ v 258 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  exact u4x4 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d12985 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 375 ∨ v 257 ∨ ¬ v 36 ∨ v 253 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ v 252 ∨ v 192 ∨ ¬ v 2 ∨ v 576 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b381 : ¬ v 381 := u3x1 h.g26.c2297 (neg2 b443) b23
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b311 : ¬ v 311 := u3x1 h.g23.c2062 (neg2 b374) b13
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b1 : ¬ v 1 := u10x0 (d12984 v h) (neg2 b15) b81 b257 b253 (neg2 b17) b258 (neg2 b3) b252 (neg2 b60)
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  exact u3x3 h.g31.c2700 (neg2 b542) (neg2 b359) b13

theorem d12986 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 443 ∨ v 33 ∨ v 508 ∨ v 35 ∨ v 6 ∨ v 543 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  exact u16x16 (d12983 v h) b443 b544 b4 b33 b508 b35 b6 b543 (neg2 b378) b509 b7 b444 (neg2 b137) b18 (neg2 b102) (neg2 b69)

theorem d12987 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 4 ∨ v 413 ∨ ¬ v 287 ∨ v 33 ∨ v 508 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 137 ∨ ¬ v 102 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b614 : ¬ v 614 := u6x0 (d11784 v h) (neg2 b546) (neg2 b347) b507 b508 b509
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b12 : ¬ v 12 := u4x1 h.g2.c235 (neg2 b4) (neg2 b34) (neg2 b38)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b414 : ¬ v 414 := u3x0 h.g25.c2195 (neg2 b353) b12
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u7x7 (d12913 v h) b414 b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)

theorem d12988 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 64 ∨ ¬ v 4 ∨ v 413 ∨ v 411 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b373 : v 373 := u7x4 (d12913 v h) b414 b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d12989 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 508 ∨ v 35 ∨ ¬ v 34 ∨ v 6 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b443 : ¬ v 443 := u20x0 (d12985 v h) b375 b257 (neg2 b36) b253 b35 (neg2 b34) (neg2 b378) (neg2 b20) (neg2 b17) b7 (neg2 b93) (neg2 b3) b252 b192 (neg2 b2) b576 b194 (neg2 b60) (neg2 b84)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b4 : v 4 := u13x0 (d12986 v h) b443 b33 b508 b35 b6 b543 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b546 : ¬ v 546 := u14x0 (d12987 v h) (neg2 b4) b413 (neg2 b287) b33 b508 b35 (neg2 b34) (neg2 b378) b509 b7 (neg2 b137) (neg2 b102) (neg2 b69)
  have b544 : v 544 := u6x3 (d10141 v h) b6 (neg2 b287) b546 b543 (neg2 b85)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b414 : v 414 := u10x0 (d12988 v h) (neg2 b64) (neg2 b4) b413 b411 (neg2 b378) b7 (neg2 b2) (neg2 b137) (neg2 b69)
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b16 : v 16 := u3x2 h.g31.c2726 (neg2 b544) (neg2 b66)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d12990 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 4 ∨ v 508 ∨ v 35 ∨ ¬ v 34 ∨ v 6 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u13x0 (d12989 v h) b508 b35 (neg2 b34) b6 (neg2 b378) (neg2 b20) b509 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b33 : v 33 := u13x2 (d12986 v h) b4 b443 b508 b35 b6 b543 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b614 : ¬ v 614 := u13x8 (d12453 v h) b62 b544 b90 (neg2 b17) b508 (neg2 b85) b8 b509 (neg2 b94) b36 (neg2 b93) b366
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b373 : v 373 := u7x4 (d12913 v h) b414 b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b15 : v 15 := u3x2 h.g23.c2055 (neg2 b373) (neg2 b66)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b9 : ¬ v 9 := u4x0 h.g0.c25 (neg2 b15) (neg2 b10) (neg2 b16)
  exact u7x7 (d12746 v h) b9 (neg2 b379) (neg2 b293) b7 b1 (neg2 b347) (neg2 b84)

theorem d12991 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 26 ∨ v 482 ∨ ¬ v 347 ∨ v 36 ∨ v 243 ∨ ¬ v 34 ∨ v 411 ∨ v 62 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b379 : ¬ v 379 := u3x1 h.g26.c2295 (neg2 b443) b21
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  exact u5x5 (d10426 v h) (neg2 b63) b10 b414 b413 b411

theorem d12992 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b6 : ¬ v 6 := u10x0 (d12982 v h) (neg2 b5) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u13x0 (d12989 v h) b508 b35 (neg2 b34) b6 (neg2 b378) (neg2 b20) b509 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b443 : ¬ v 443 := u14x0 (d12991 v h) b26 b482 (neg2 b347) b36 b243 (neg2 b34) b411 b62 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b4 : v 4 := u14x1 (d12990 v h) b443 b508 b35 (neg2 b34) b6 b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b33 : ¬ v 33 := u4x2 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b34)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b546 : ¬ v 546 := u14x0 (d12987 v h) (neg2 b4) b413 (neg2 b287) b33 b508 b35 (neg2 b34) (neg2 b378) b509 b7 (neg2 b137) (neg2 b102) (neg2 b69)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b544 : v 544 := u6x3 (d10141 v h) b6 (neg2 b287) b546 b543 (neg2 b85)
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b414 : v 414 := u12x6 (d12448 v h) (neg2 b544) (neg2 b59) b58 b413 b411 (neg2 b34) (neg2 b3) b158 b123 (neg2 b102) (neg2 b75)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  exact u5x5 (d10273 v h) b35 (neg2 b287) b614 b612 (neg2 b102)

theorem d12993 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 544 ∨ v 4 ∨ v 373 ∨ v 6 ∨ v 543 ∨ ¬ v 378 ∨ v 7 ∨ v 444 ∨ ¬ v 137 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d12994 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 373 ∨ ¬ v 36 ∨ ¬ v 377 ∨ v 35 ∨ ¬ v 34 ∨ v 6 ∨ v 62 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b443 : v 443 := u12x0 (d12993 v h) b544 b4 b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b375 : v 375 := u20x1 (d12985 v h) (neg2 b443) b257 (neg2 b36) b253 b35 (neg2 b34) (neg2 b378) (neg2 b20) (neg2 b17) b7 (neg2 b93) (neg2 b3) b252 b192 (neg2 b2) b576 b194 (neg2 b60) (neg2 b84)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b327 : v 327 := u7x2 (d12103 v h) (neg2 b323) (neg2 b137) (neg2 b69) b328 b324 b325
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b334 : v 334 := u7x2 (d10071 v h) b4 (neg2 b85) b331 (neg2 b329) b333 b330
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b27 : v 27 := u5x3 (d9956 v h) b62 (neg2 b377) b490 b489
  have b29 : ¬ v 29 := u4x1 h.g5.c491 (neg2 b27) (neg2 b51) (neg2 b53)
  exact u4x4 (d10462 v h) (neg2 b101) b29 b243 b242

theorem d12995 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 443 ∨ v 544 ∨ ¬ v 4 ∨ v 373 ∨ v 6 ∨ v 543 ∨ ¬ v 378 ∨ v 7 ∨ v 444 ∨ ¬ v 137 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d12996 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 544 ∨ ¬ v 4 ∨ v 373 ∨ ¬ v 508 ∨ ¬ v 34 ∨ v 6 ∨ ¬ v 5 ∨ v 62 ∨ v 8 ∨ v 476 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b414 : v 414 := u13x0 (d12995 v h) b443 b544 (neg2 b4) b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b334 : v 334 := u6x1 (d10070 v h) b90 b331 (neg2 b329) b333 b330
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b489 : ¬ v 489 := u2x0 h.g28.c2477 (neg2 b287)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b27 : v 27 := u5x3 (d9956 v h) b62 (neg2 b377) b490 b489
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b101 : ¬ v 101 := u3x1 h.g19.c1747 (neg2 b334) b26
  have b38 : ¬ v 38 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b34)
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d12997 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 4 ∨ ¬ v 36 ∨ v 35 ∨ ¬ v 34 ∨ v 6 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b375 : v 375 := u20x1 (d12985 v h) (neg2 b443) b257 (neg2 b36) b253 b35 (neg2 b34) (neg2 b378) (neg2 b20) (neg2 b17) b7 (neg2 b93) (neg2 b3) b252 b192 (neg2 b2) b576 b194 (neg2 b60) (neg2 b84)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b14 : ¬ v 14 := u4x1 h.g2.c236 (neg2 b4) (neg2 b34) (neg2 b39)
  have b334 : v 334 := u6x1 (d10070 v h) b90 b331 (neg2 b329) b333 b330
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b100 : ¬ v 100 := u3x1 h.g19.c1746 (neg2 b334) b18
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  exact u2x2 h.g11.c943 (neg2 b184) b100

theorem d12998 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 508 ∨ ¬ v 34 ∨ v 6 ∨ ¬ v 5 ∨ v 62 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b4 : v 4 := u14x0 (d12994 v h) b373 (neg2 b36) (neg2 b377) b35 (neg2 b34) b6 b62 (neg2 b20) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b443 : ¬ v 443 := u13x0 (d12997 v h) (neg2 b4) (neg2 b36) b35 (neg2 b34) b6 (neg2 b378) (neg2 b20) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b544 : v 544 := u15x1 (d12996 v h) b443 (neg2 b4) b373 (neg2 b508) (neg2 b34) b6 (neg2 b5) b62 b8 b476 b7 b18 (neg2 b60) (neg2 b69)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b475 : v 475 := u8x1 (d12363 v h) b1 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b208 : v 208 := u5x3 (d12120 v h) (neg2 b475) (neg2 b173) b206 b207
  exact u4x4 (d8733 v h) (neg2 b475) b443 (neg2 b208) (neg2 b173)

theorem d12999 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 4 ∨ ¬ v 208 ∨ ¬ v 508 ∨ ¬ v 34 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b312 : ¬ v 312 := u2x0 h.g17.c1562 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b373 : v 373 := u12x3 (d12993 v h) b443 b544 b4 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b281 : ¬ v 281 := u9x0 (d12977 v h) b475 b26 b544 b4 (neg2 b378) b8 b476 (neg2 b85)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b213 : v 213 := u10x3 (d5437 v h) b136 b29 (neg2 b2) b1 b4 b6 b7 (neg2 b9) (neg2 b5)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b80 : v 80 := u6x0 (d9860 v h) (neg2 b72) b218 b219 b8 b217
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b313 : ¬ v 313 := u3x0 h.g18.c1580 (neg2 b80) b31
  have b361 : ¬ v 361 := u3x0 h.g22.c1952 (neg2 b80) b31
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d13000 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 227 ∨ v 297 ∨ ¬ v 27 ∨ v 345 ∨ v 298 ∨ v 346 ∨ v 36 ∨ ¬ v 508 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 476 ∨ v 7 ∨ ¬ v 2 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inl z))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b40 : ¬ v 40 := u4x3 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b382 : ¬ v 382 := u3x1 h.g27.c2424 (neg2 b475) b32
  exact u2x2 h.g37.c3247 b382 b66

theorem d13001 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 5 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u10x0 (d12982 v h) (neg2 b5) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b508 : v 508 := u11x0 (d12992 v h) (neg2 b34) (neg2 b5) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b36 : ¬ v 36 := u13x0 (d12998 v h) (neg2 b508) (neg2 b34) b6 (neg2 b5) b62 (neg2 b20) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b443 : ¬ v 443 := u17x0 (d13000 v h) b227 b297 (neg2 b27) b345 b298 b346 b36 (neg2 b508) (neg2 b34) (neg2 b5) b476 b7 (neg2 b2) b229 (neg2 b60) (neg2 b84)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b4 : v 4 := u15x1 (d12999 v h) b443 (neg2 b208) (neg2 b508) (neg2 b34) b6 (neg2 b5) (neg2 b378) b8 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b33 : ¬ v 33 := u4x2 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b34)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b544 : v 544 := u15x1 (d12996 v h) b443 (neg2 b4) b373 (neg2 b508) (neg2 b34) b6 (neg2 b5) b62 b8 b476 b7 b18 (neg2 b60) (neg2 b69)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  exact u4x4 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d13002 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 38 ∨ v 78 ∨ v 414 ∨ v 544 ∨ v 600 ∨ v 413 ∨ v 508 ∨ v 62 ∨ ¬ v 20 ∨ v 509 ∨ ¬ v 17 ∨ v 148 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b599 : ¬ v 599 := u3x0 h.g37.c3308 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b365 : ¬ v 365 := u5x1 (d10123 v h) b40 b509 b508 b507
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b293 : ¬ v 293 := u6x1 (d10249 v h) b8 b602 b600 (neg2 b99) b599
  have b317 : v 317 := u5x0 (d10247 v h) b602 b600 (neg2 b99) b599
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b546 : v 546 := u6x2 (d10138 v h) (neg2 b317) b16 b544 b543 (neg2 b85)
  have b341 : ¬ v 341 := u3x1 h.g31.c2739 (neg2 b546) b8
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b32 : v 32 := u5x2 (d9972 v h) b62 (neg2 b382) b505 b506
  exact u4x4 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d13003 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ v 36 ∨ v 414 ∨ v 34 ∨ v 62 ∨ v 8 ∨ v 509 ∨ v 476 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b614 : ¬ v 614 := u12x6 (d12457 v h) b62 b475 b508 b414 b8 b509 b7 (neg2 b2) b36 (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u5x5 (d10276 v h) b36 (neg2 b293) b614 b612 (neg2 b102)

theorem d13004 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ v 575 ∨ v 81 ∨ ¬ v 25 ∨ v 263 ∨ v 507 ∨ v 262 ∨ v 612 ∨ v 508 ∨ v 509 ∨ ¬ v 17 ∨ ¬ v 93 ∨ ¬ v 3 ∨ v 576 ∨ ¬ v 102 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  have b614 : ¬ v 614 := u6x0 (d11784 v h) (neg2 b546) (neg2 b347) b507 b508 b509
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  exact u4x4 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d13005 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 81 ∨ ¬ v 25 ∨ v 263 ∨ v 88 ∨ ¬ v 17 ∨ v 258 ∨ ¬ v 3 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  exact u4x4 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d13006 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 5 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b34 : ¬ v 34 := u10x0 (d13001 v h) (neg2 b5) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b6 : ¬ v 6 := u10x0 (d12982 v h) (neg2 b5) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b600 : ¬ v 600 := u3x0 h.g37.c3315 (neg2 b60) b4
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u7x0 (d12166 v h) b286 b4 b285 b414 (neg2 b85) b282
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b36 : ¬ v 36 := u17x0 (d13002 v h) (neg2 b38) b78 b414 b544 b600 b413 b508 b62 (neg2 b20) b509 (neg2 b17) b148 (neg2 b3) (neg2 b85) b18 (neg2 b73)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b475 : v 475 := u12x0 (d13003 v h) b36 b414 b34 b62 b8 b509 b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b10 : ¬ v 10 := u9x0 (d13005 v h) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : v 21 := u3x2 h.g26.c2295 (neg2 b443) (neg2 b379)
  have b29 : v 29 := u3x2 h.g27.c2421 (neg2 b475) (neg2 b379)
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d13007 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 38 ∨ v 544 ∨ v 414 ∨ v 413 ∨ v 508 ∨ v 62 ∨ ¬ v 20 ∨ v 509 ∨ ¬ v 17 ∨ v 148 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b600 : v 600 := u17x5 (d13002 v h) (neg2 b36) (neg2 b38) b78 b414 b544 b413 b508 b62 (neg2 b20) b509 (neg2 b17) b148 (neg2 b3) (neg2 b85) b18 (neg2 b73)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b66 : v 66 := u2x1 h.g37.c3312 (neg2 b600)
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d13008 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b6 : ¬ v 6 := u10x0 (d12982 v h) (neg2 b5) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b34 : ¬ v 34 := u10x0 (d13001 v h) (neg2 b5) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b4 : v 4 := u10x0 (d13006 v h) (neg2 b5) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b64 : ¬ v 64 := u10x1 (d12988 v h) b414 (neg2 b4) b413 b411 (neg2 b378) b7 (neg2 b2) (neg2 b137) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b36 : ¬ v 36 := u15x0 (d13007 v h) (neg2 b38) b544 b414 b413 b508 b62 (neg2 b20) b509 (neg2 b17) b148 (neg2 b3) (neg2 b85) b18 (neg2 b73)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b475 : v 475 := u12x0 (d13003 v h) b36 b414 b34 b62 b8 b509 b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b30 : v 30 := u3x2 h.g27.c2422 (neg2 b475) (neg2 b380)
  have b22 : v 22 := u3x2 h.g26.c2296 (neg2 b443) (neg2 b380)
  exact u4x4 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d13009 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 414 ∨ v 544 ∨ v 508 ∨ ¬ v 36 ∨ v 123 ∨ v 62 ∨ ¬ v 20 ∨ v 509 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b373 : v 373 := u7x4 (d12913 v h) b414 b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b38 : ¬ v 38 := u15x1 (d13007 v h) (neg2 b36) b544 b414 b413 b508 b62 (neg2 b20) b509 (neg2 b17) b148 (neg2 b3) (neg2 b85) b18 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d13010 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 4 ∨ v 508 ∨ v 507 ∨ ¬ v 36 ∨ ¬ v 378 ∨ v 8 ∨ ¬ v 20 ∨ v 509 ∨ v 476 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b341 : ¬ v 341 := u7x2 (d12894 v h) b8 (neg2 b281) (neg2 b378) b544 b4 (neg2 b85)
  have b286 : v 286 := u6x2 (d12178 v h) (neg2 b281) b285 (neg2 b137) (neg2 b60) (neg2 b69)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b99 : ¬ v 99 := u3x1 h.g15.c1373 (neg2 b286) b4
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d13011 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 508 ∨ ¬ v 36 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b5 : ¬ v 5 := u9x0 (d13008 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b413 : ¬ v 413 := u13x0 (d13010 v h) b4 b508 b507 (neg2 b36) (neg2 b378) b8 (neg2 b20) b509 b476 b18 (neg2 b60) (neg2 b69)
  have b414 : v 414 := u14x1 (d13009 v h) b413 b544 b508 (neg2 b36) b123 b62 (neg2 b20) b509 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b208 : v 208 := u5x3 (d12120 v h) (neg2 b475) (neg2 b173) b206 b207
  have b263 : v 263 := u9x3 (d13005 v h) (neg2 b10) b81 (neg2 b25) b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u2x2 h.g14.c1245 (neg2 b263) (neg2 b94)

theorem d13012 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 445 ∨ ¬ v 4 ∨ v 508 ∨ v 507 ∨ ¬ v 36 ∨ ¬ v 34 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ v 476 ∨ v 7 ∨ ¬ v 3 ∨ v 192 ∨ ¬ v 2 ∨ v 444 ∨ v 194 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b35 : ¬ v 35 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b34)
  have b443 : ¬ v 443 := u16x0 (d12973 v h) (neg2 b36) b35 (neg2 b34) b1 (neg2 b6) (neg2 b378) (neg2 b20) b476 b7 (neg2 b3) b192 (neg2 b2) b194 (neg2 b75) (neg2 b84)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d13013 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 19 ∨ v 6 ∨ ¬ v 281 ∨ v 414 ∨ v 544 ∨ ¬ v 4 ∨ v 5 ∨ v 543 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 137 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b373 : v 373 := u13x4 (d12995 v h) b414 b443 b544 (neg2 b4) b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : v 575 := u6x4 (d10200 v h) (neg2 b281) b18 b576 b578 (neg2 b93)
  exact u3x3 h.g34.c3051 (neg2 b575) (neg2 b377) b19

theorem d13014 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 544 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : v 4 := u11x0 (d13011 v h) b508 (neg2 b36) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b5 : ¬ v 5 := u9x0 (d13008 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b413 : v 413 := u14x0 (d13009 v h) b414 b544 b508 (neg2 b36) b123 b62 (neg2 b20) b509 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b286 : v 286 := u6x2 (d12178 v h) (neg2 b281) b285 (neg2 b137) (neg2 b60) (neg2 b69)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b100 : ¬ v 100 := u3x1 h.g15.c1374 (neg2 b286) b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b6 : ¬ v 6 := u19x0 (d13012 v h) b445 (neg2 b4) b508 b507 (neg2 b36) (neg2 b34) (neg2 b378) (neg2 b20) b509 b476 b7 (neg2 b3) b192 (neg2 b2) b444 b194 (neg2 b75) (neg2 b84)
  have b35 : v 35 := u13x2 (d12989 v h) (neg2 b36) b508 (neg2 b34) b6 (neg2 b378) (neg2 b20) b509 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b443 : v 443 := u17x0 (d13013 v h) b19 b6 (neg2 b281) b414 b544 (neg2 b4) b5 b543 (neg2 b378) b7 (neg2 b93) b576 b444 (neg2 b137) b18 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d13015 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 90 ∨ ¬ v 4 ∨ ¬ v 347 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 17 ∨ ¬ v 93 ∨ ¬ v 3 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b334 : v 334 := u6x1 (d10070 v h) b90 b331 (neg2 b329) b333 b330
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b34)
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b349 : v 349 := u6x3 (d10091 v h) b90 b352 (neg2 b347) b351 b348
  have b49 : ¬ v 49 := u4x2 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b53)
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b63 : ¬ v 63 := u2x1 h.g21.c1857 (neg2 b349)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b575 : ¬ v 575 := u2x0 h.g34.c3048 (neg2 b83)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g29.c2580 (neg2 b513) b299

theorem d13016 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u9x0 (d13008 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b4 : v 4 := u11x0 (d13011 v h) b508 (neg2 b36) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b414 : ¬ v 414 := u13x0 (d13015 v h) b90 (neg2 b4) (neg2 b347) b33 (neg2 b34) (neg2 b17) (neg2 b93) (neg2 b3) b18 (neg2 b102) (neg2 b60) b241
  have b544 : v 544 := u13x1 (d13014 v h) b414 b508 (neg2 b36) (neg2 b34) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b413 : v 413 := u10x3 (d12988 v h) b414 (neg2 b64) (neg2 b4) b411 (neg2 b378) b7 (neg2 b2) (neg2 b137) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b286 : v 286 := u6x2 (d12178 v h) (neg2 b281) b285 (neg2 b137) (neg2 b60) (neg2 b69)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b100 : ¬ v 100 := u3x1 h.g15.c1374 (neg2 b286) b18
  have b6 : ¬ v 6 := u19x0 (d13012 v h) b445 (neg2 b4) b508 b507 (neg2 b36) (neg2 b34) (neg2 b378) (neg2 b20) b509 b476 b7 (neg2 b3) b192 (neg2 b2) b444 b194 (neg2 b75) (neg2 b84)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b35 : v 35 := u13x2 (d12989 v h) (neg2 b36) b508 (neg2 b34) b6 (neg2 b378) (neg2 b20) b509 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b335 : ¬ v 335 := u3x1 h.g35.c3076 (neg2 b578) b19
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b443 : v 443 := u4x2 (d10342 v h) b335 b445 b444
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d13017 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 4 ∨ v 33 ∨ ¬ v 36 ∨ v 123 ∨ ¬ v 378 ∨ v 8 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b341 : ¬ v 341 := u7x2 (d12894 v h) b8 (neg2 b281) (neg2 b378) b544 b4 (neg2 b85)
  have b286 : v 286 := u6x2 (d12178 v h) (neg2 b281) b285 (neg2 b137) (neg2 b60) (neg2 b69)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b99 : ¬ v 99 := u3x1 h.g15.c1373 (neg2 b286) b4
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13018 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 373 ∨ v 33 ∨ ¬ v 36 ∨ v 123 ∨ ¬ v 378 ∨ v 8 ∨ ¬ v 20 ∨ v 476 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b413 : ¬ v 413 := u12x0 (d13017 v h) b4 b33 (neg2 b36) b123 (neg2 b378) b8 (neg2 b20) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b334 : v 334 := u7x2 (d10071 v h) b4 (neg2 b85) b331 (neg2 b329) b333 b330
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b99 : ¬ v 99 := u3x1 h.g19.c1745 (neg2 b334) b4
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13019 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 281 ∨ ¬ v 4 ∨ ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 34 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ v 192 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ v 18 ∨ v 194 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b35 : ¬ v 35 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b34)
  have b443 : ¬ v 443 := u16x0 (d12973 v h) (neg2 b36) b35 (neg2 b34) b1 (neg2 b6) (neg2 b378) (neg2 b20) b476 b7 (neg2 b3) b192 (neg2 b2) b194 (neg2 b75) (neg2 b84)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  exact u6x6 (d10200 v h) (neg2 b281) b18 b576 b578 b575 (neg2 b93)

theorem d13020 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 544 ∨ ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 5 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b4 : v 4 := u13x0 (d13018 v h) b373 b33 (neg2 b36) b123 (neg2 b378) b8 (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b286 : v 286 := u6x2 (d12178 v h) (neg2 b281) b285 (neg2 b137) (neg2 b60) (neg2 b69)
  have b100 : ¬ v 100 := u3x1 h.g15.c1374 (neg2 b286) b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b6 : ¬ v 6 := u21x0 (d13019 v h) (neg2 b281) (neg2 b4) (neg2 b508) (neg2 b36) (neg2 b34) (neg2 b378) (neg2 b20) b476 (neg2 b17) b7 (neg2 b93) (neg2 b3) b192 (neg2 b2) b576 b444 b18 b194 (neg2 b75) (neg2 b84)
  have b443 : v 443 := u13x1 (d12995 v h) b414 b544 (neg2 b4) b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d13021 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 329 ∨ ¬ v 4 ∨ ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 34 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 3 ∨ v 192 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ v 18 ∨ v 194 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b35 : ¬ v 35 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b34)
  have b443 : ¬ v 443 := u16x0 (d12973 v h) (neg2 b36) b35 (neg2 b34) b1 (neg2 b6) (neg2 b378) (neg2 b20) b476 b7 (neg2 b3) b192 (neg2 b2) b194 (neg2 b75) (neg2 b84)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b575 : v 575 := u8x3 (d11247 v h) (neg2 b329) b19 b443 (neg2 b93) b576 b444 b18
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  exact u3x3 h.g34.c3051 (neg2 b575) (neg2 b377) b19

theorem d13022 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 6 ∨ ¬ v 414 ∨ v 544 ∨ ¬ v 4 ∨ v 373 ∨ v 5 ∨ v 543 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 85 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d13023 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 5 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b4 : v 4 := u13x0 (d13018 v h) b373 b33 (neg2 b36) b123 (neg2 b378) b8 (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b414 : v 414 := u14x0 (d13020 v h) b544 (neg2 b508) (neg2 b36) (neg2 b34) b5 (neg2 b378) (neg2 b20) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b334 : v 334 := u6x1 (d10070 v h) b90 b331 (neg2 b329) b333 b330
  have b100 : ¬ v 100 := u3x1 h.g19.c1746 (neg2 b334) b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b6 : ¬ v 6 := u21x0 (d13021 v h) (neg2 b329) (neg2 b4) (neg2 b508) (neg2 b36) (neg2 b34) (neg2 b378) (neg2 b20) b476 (neg2 b17) b7 (neg2 b93) (neg2 b3) b192 (neg2 b2) b576 b444 b18 b194 (neg2 b75) (neg2 b84)
  have b287 : ¬ v 287 := u12x0 (d13022 v h) b6 (neg2 b414) b544 (neg2 b4) b373 b5 b543 (neg2 b378) b7 (neg2 b85) (neg2 b2)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b443 : v 443 := u5x3 (d10344 v h) (neg2 b329) b18 b445 b444
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d13024 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 34 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b5 : ¬ v 5 := u9x0 (d13008 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b508 : v 508 := u11x0 (d13016 v h) (neg2 b36) (neg2 b34) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b4 : v 4 := u13x0 (d13018 v h) b373 b33 (neg2 b36) b123 (neg2 b378) b8 (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b544 : v 544 := u13x0 (d13023 v h) (neg2 b508) (neg2 b36) (neg2 b34) b5 (neg2 b378) (neg2 b20) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b475 : v 475 := u8x1 (d12363 v h) b1 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b208 : v 208 := u5x3 (d12120 v h) (neg2 b475) (neg2 b173) b206 b207
  have b263 : v 263 := u9x3 (d13005 v h) (neg2 b10) b81 (neg2 b25) b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u2x2 h.g14.c1245 (neg2 b263) (neg2 b94)

theorem d13025 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 482 ∨ ¬ v 347 ∨ v 544 ∨ v 297 ∨ ¬ v 27 ∨ v 298 ∨ v 62 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 294 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b494 : ¬ v 494 := u2x0 h.g28.c2491 (neg2 b347)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b293 : v 293 := u2x1 h.g28.c2454 (neg2 b481)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b45 : ¬ v 45 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b41)
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  exact u2x2 h.g28.c2489 (neg2 b493) b45

theorem d13026 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 33 ∨ v 414 ∨ v 508 ∨ v 4 ∨ v 36 ∨ v 62 ∨ v 8 ∨ v 509 ∨ v 476 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b6 : ¬ v 6 := u12x0 (d13025 v h) b482 (neg2 b347) b544 b297 (neg2 b27) b298 b62 b8 (neg2 b3) (neg2 b85) b294
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b373 : v 373 := u12x3 (d12993 v h) b443 b544 b4 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b614 : ¬ v 614 := u12x6 (d12457 v h) b62 b475 b508 b414 b8 b509 b7 (neg2 b2) b36 (neg2 b60) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u5x5 (d10276 v h) b36 (neg2 b293) b614 b612 (neg2 b102)

theorem d13027 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 482 ∨ ¬ v 347 ∨ v 36 ∨ ¬ v 34 ∨ v 5 ∨ v 411 ∨ v 62 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b26 : v 26 := u14x1 (d12991 v h) (neg2 b443) b482 (neg2 b347) b36 b243 (neg2 b34) b411 b62 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b13 : ¬ v 13 := u9x1 (d12501 v h) (neg2 b34) b79 (neg2 b26) (neg2 b27) b192 (neg2 b2) b194 (neg2 b75)
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d13028 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 4 ∨ ¬ v 34 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u10x0 (d13024 v h) (neg2 b34) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b5 : ¬ v 5 := u9x0 (d13008 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b6 : ¬ v 6 := u12x0 (d13025 v h) b482 (neg2 b347) b544 b297 (neg2 b27) b298 b62 b8 (neg2 b3) (neg2 b85) b294
  have b443 : ¬ v 443 := u13x0 (d13027 v h) b482 (neg2 b347) b36 (neg2 b34) b5 b411 b62 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b35 : v 35 := u14x3 (d12990 v h) b443 b4 b508 (neg2 b34) b6 b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b575 : ¬ v 575 := u2x0 h.g34.c3047 (neg2 b82)
  have b33 : v 33 := u14x1 (d13026 v h) b443 b414 b508 b4 b36 b62 b8 b509 b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  exact u4x4 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d13029 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ v 414 ∨ v 4 ∨ v 297 ∨ ¬ v 94 ∨ v 298 ∨ ¬ v 34 ∨ v 5 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b293 : ¬ v 293 := u8x2 (d12839 v h) b7 b375 b373 b298 b297 b294 (neg2 b84)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : ¬ v 341 := u7x2 (d12894 v h) b8 (neg2 b281) (neg2 b378) b544 b4 (neg2 b85)
  have b286 : v 286 := u6x2 (d12178 v h) (neg2 b281) b285 (neg2 b137) (neg2 b60) (neg2 b69)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b99 : ¬ v 99 := u3x1 h.g15.c1373 (neg2 b286) b4
  have b100 : ¬ v 100 := u3x1 h.g15.c1374 (neg2 b286) b18
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b26 : ¬ v 26 := u9x3 (d12501 v h) (neg2 b34) (neg2 b13) b79 (neg2 b27) b192 (neg2 b2) b194 (neg2 b75)
  have b582 : ¬ v 582 := u3x0 h.g35.c3120 (neg2 b353) b30
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  exact u6x6 (d10213 v h) (neg2 b281) b26 b582 b579 (neg2 b94) b580

theorem d13030 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 575 ∨ v 19 ∨ v 443 ∨ v 612 ∨ ¬ v 33 ∨ v 544 ∨ ¬ v 208 ∨ v 36 ∨ v 543 ∨ v 8 ∨ ¬ v 17 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u3x2 h.g39.c3458 (neg2 b614) (neg2 b353)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  exact u3x3 h.g35.c3079 (neg2 b578) (neg2 b353) b22

theorem d13031 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 443 ∨ v 540 ∨ v 612 ∨ ¬ v 377 ∨ ¬ v 33 ∨ ¬ v 9 ∨ v 58 ∨ ¬ v 63 ∨ v 544 ∨ v 4 ∨ ¬ v 208 ∨ v 36 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b477 : ¬ v 477 := u17x0 (d13030 v h) b575 b19 b443 b612 (neg2 b33) b544 (neg2 b208) b36 b543 b8 (neg2 b17) (neg2 b173) (neg2 b85) b576 b444 (neg2 b102)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b281 : ¬ v 281 := u7x1 (d12894 v h) b8 (neg2 b341) (neg2 b378) b544 b4 (neg2 b85)
  have b379 : v 379 := u7x1 (d10537 v h) b7 (neg2 b341) b58 b70 b346 b345
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  have b15 : v 15 := u6x0 (d10134 v h) (neg2 b317) b542 b540 b539 (neg2 b84)
  have b10 : ¬ v 10 := u4x2 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b16)
  exact u5x5 (d9913 v h) (neg2 b63) (neg2 b379) b10 b430 b429

theorem d13032 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 227 ∨ v 580 ∨ v 579 ∨ v 28 ∨ v 540 ∨ v 297 ∨ ¬ v 94 ∨ v 298 ∨ v 36 ∨ ¬ v 34 ∨ v 539 ∨ v 8 ∨ v 7 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b13 : v 13 := u10x5 (d6137 v h) (neg2 b293) (neg2 b84) b540 b28 b579 (neg2 b94) b539 b580 b7
  have b80 : ¬ v 80 := u3x1 h.g16.c1444 (neg2 b295) b28
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  exact u2x2 h.g12.c1108 (neg2 b228) b39

theorem d13033 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 33 ∨ ¬ v 9 ∨ v 61 ∨ v 58 ∨ ¬ v 59 ∨ ¬ v 63 ∨ v 4 ∨ v 36 ∨ ¬ v 34 ∨ v 5 ∨ v 62 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b19 : v 19 := u25x0 (d13031 v h) b443 b540 b612 (neg2 b377) (neg2 b33) (neg2 b9) b58 (neg2 b63) b544 b4 (neg2 b208) b36 (neg2 b378) b8 b476 (neg2 b17) b7 (neg2 b173) (neg2 b85) b576 b444 b18 (neg2 b102) (neg2 b84)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b25 : ¬ v 25 := u4x2 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b293 : ¬ v 293 := u19x0 (d13032 v h) b227 b580 b579 b28 b540 b297 (neg2 b94) b298 b36 (neg2 b34) b539 b8 b7 (neg2 b85) (neg2 b2) b229 (neg2 b60) (neg2 b84)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b281 : ¬ v 281 := u7x1 (d12894 v h) b8 (neg2 b341) (neg2 b378) b544 b4 (neg2 b85)
  have b379 : v 379 := u7x1 (d10537 v h) b7 (neg2 b341) b58 b70 b346 b345
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b287 : ¬ v 287 := u6x1 (d10129 v h) b5 b542 b540 b539 (neg2 b84)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b10 : v 10 := u5x2 (d9913 v h) (neg2 b63) (neg2 b379) b430 b429
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  exact u5x5 (d9936 v h) b61 (neg2 b379) b21 b461 b462

theorem d13034 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 508 ∨ v 4 ∨ v 36 ∨ ¬ v 34 ∨ v 5 ∨ v 62 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b443 : v 443 := u19x0 (d13033 v h) (neg2 b33) (neg2 b9) b61 b58 (neg2 b59) (neg2 b63) b4 b36 (neg2 b34) b5 b62 (neg2 b20) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b65 : ¬ v 65 := u3x1 h.g23.c2054 (neg2 b373) b13
  have b381 : ¬ v 381 := u3x1 h.g26.c2297 (neg2 b443) b23
  exact u2x2 h.g33.c2950 b381 b65

theorem d13035 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 34 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u10x0 (d13024 v h) (neg2 b34) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b5 : ¬ v 5 := u9x0 (d13008 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b508 : v 508 := u11x0 (d13028 v h) b4 (neg2 b34) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b373 : ¬ v 373 := u14x0 (d13034 v h) (neg2 b508) b4 b36 (neg2 b34) b5 b62 (neg2 b20) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b414 : v 414 := u16x1 (d13029 v h) b373 b4 b297 (neg2 b94) b298 (neg2 b34) b5 (neg2 b378) (neg2 b20) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b334 : v 334 := u7x2 (d10071 v h) b4 (neg2 b85) b331 (neg2 b329) b333 b330
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b99 : ¬ v 99 := u3x1 h.g19.c1745 (neg2 b334) b4
  have b100 : ¬ v 100 := u3x1 h.g19.c1746 (neg2 b334) b18
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b26 : ¬ v 26 := u9x3 (d12501 v h) (neg2 b34) (neg2 b13) b79 (neg2 b27) b192 (neg2 b2) b194 (neg2 b75)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d13036 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ ¬ v 34 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : v 4 := u10x0 (d13035 v h) (neg2 b34) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b34)
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b36 : ¬ v 36 := u10x0 (d13024 v h) (neg2 b34) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b5 : ¬ v 5 := u9x0 (d13008 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b414 : ¬ v 414 := u13x0 (d13015 v h) b90 (neg2 b4) (neg2 b347) b33 (neg2 b34) (neg2 b17) (neg2 b93) (neg2 b3) b18 (neg2 b102) (neg2 b60) b241
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b443 : ¬ v 443 := u13x0 (d13027 v h) b482 (neg2 b347) b36 (neg2 b34) b5 b411 b62 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b614 : ¬ v 614 := u12x6 (d12457 v h) b62 b475 b508 b414 b8 b509 b7 (neg2 b2) b36 (neg2 b60) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  exact u3x3 h.g39.c3437 (neg2 b612) (neg2 b59) b33

theorem d13037 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 414 ∨ v 544 ∨ v 373 ∨ ¬ v 63 ∨ ¬ v 4 ∨ ¬ v 208 ∨ ¬ v 34 ∨ v 543 ∨ ¬ v 378 ∨ v 476 ∨ v 7 ∨ ¬ v 173 ∨ v 444 ∨ ¬ v 137 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b34)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b6 : v 6 := u13x5 (d12995 v h) b414 b443 b544 (neg2 b4) b373 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b35 : ¬ v 35 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b34)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  exact u3x3 h.g39.c3441 (neg2 b612) (neg2 b63) b37

theorem d13038 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 544 ∨ v 373 ∨ ¬ v 63 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 34 ∨ v 5 ∨ v 543 ∨ ¬ v 378 ∨ v 476 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b87 : ¬ v 87 := u4x0 (d7132 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b286 : v 286 := u6x2 (d12178 v h) (neg2 b281) b285 (neg2 b137) (neg2 b60) (neg2 b69)
  have b100 : ¬ v 100 := u3x1 h.g15.c1374 (neg2 b286) b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b443 : v 443 := u18x0 (d13037 v h) b414 b544 b373 (neg2 b63) (neg2 b4) (neg2 b208) (neg2 b34) b543 (neg2 b378) b476 b7 (neg2 b173) b444 (neg2 b137) b18 (neg2 b102) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d13039 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 414 ∨ v 544 ∨ v 373 ∨ ¬ v 4 ∨ ¬ v 208 ∨ v 5 ∨ v 543 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b61 : ¬ v 61 := u3x1 h.g31.c2681 (neg2 b540) b5
  have b6 : v 6 := u12x1 (d13022 v h) (neg2 b287) (neg2 b414) b544 (neg2 b4) b373 b5 b543 (neg2 b378) b7 (neg2 b85) (neg2 b2)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  exact u8x8 (d11247 v h) (neg2 b329) b19 b443 b575 (neg2 b93) b576 b444 b18

theorem d13040 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ v 373 ∨ ¬ v 63 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 34 ∨ v 5 ∨ v 543 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b87 : ¬ v 87 := u4x0 (d7132 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b414 : v 414 := u15x0 (d13038 v h) b544 b373 (neg2 b63) (neg2 b4) b36 (neg2 b34) b5 b543 (neg2 b378) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b334 : v 334 := u6x1 (d10070 v h) b90 b331 (neg2 b329) b333 b330
  have b100 : ¬ v 100 := u3x1 h.g19.c1746 (neg2 b334) b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b443 : v 443 := u20x0 (d13039 v h) (neg2 b414) b544 b373 (neg2 b4) (neg2 b208) b5 b543 (neg2 b378) b476 (neg2 b17) b7 (neg2 b173) (neg2 b3) (neg2 b85) (neg2 b2) b576 b444 b18 (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d13041 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u9x0 (d13008 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : ¬ v 36 := u10x0 (d13024 v h) (neg2 b34) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b4 : v 4 := u10x0 (d13035 v h) (neg2 b34) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b33 : ¬ v 33 := u4x2 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b34)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b508 : v 508 := u10x0 (d13036 v h) (neg2 b34) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b544 : v 544 := u15x0 (d13040 v h) b373 (neg2 b63) (neg2 b4) b36 (neg2 b34) b5 b543 (neg2 b378) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b25 : ¬ v 25 := u9x2 (d13005 v h) (neg2 b10) b81 b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d13042 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b34 : ¬ v 34 := u9x0 (d13041 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b5 : ¬ v 5 := u9x0 (d13008 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b4 : v 4 := u11x0 (d13011 v h) b508 (neg2 b36) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b544 : v 544 := u14x2 (d13009 v h) b413 b414 b508 (neg2 b36) b123 b62 (neg2 b20) b509 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b64 : ¬ v 64 := u10x1 (d12988 v h) b414 (neg2 b4) b413 b411 (neg2 b378) b7 (neg2 b2) (neg2 b137) (neg2 b69)
  exact u2x2 h.g31.c2718 (neg2 b544) b64

theorem d13043 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b34 : ¬ v 34 := u9x0 (d13041 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b36 : ¬ v 36 := u9x0 (d13042 v h) b62 b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b475 : v 475 := u12x0 (d13003 v h) b36 b414 b34 b62 b8 b509 b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b10 : ¬ v 10 := u9x0 (d13005 v h) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : v 21 := u3x2 h.g26.c2295 (neg2 b443) (neg2 b379)
  have b29 : v 29 := u3x2 h.g27.c2421 (neg2 b475) (neg2 b379)
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d13044 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 4 ∨ v 508 ∨ v 33 ∨ ¬ v 36 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 20 ∨ v 509 ∨ v 476 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b413 : ¬ v 413 := u13x0 (d13010 v h) b4 b508 b507 (neg2 b36) (neg2 b378) b8 (neg2 b20) b509 b476 b18 (neg2 b60) (neg2 b69)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b123 : v 123 := u13x4 (d13018 v h) b4 b373 b33 (neg2 b36) (neg2 b378) b8 (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b414 : v 414 := u5x2 (d10422 v h) (neg2 b62) b8 b413 b411
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  exact u5x5 (d12120 v h) (neg2 b475) (neg2 b173) b206 b208 b207

theorem d13045 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 378 ∨ v 33 ∨ ¬ v 36 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 20 ∨ v 476 ∨ v 7 ∨ ¬ v 173 ∨ v 18 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  exact u10x10 (d12969 v h) (neg2 b62) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)

theorem d13046 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 33 ∨ ¬ v 36 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 20 ∨ v 476 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b208 : ¬ v 208 := u14x0 (d13045 v h) b378 b33 (neg2 b36) (neg2 b62) b8 (neg2 b20) b476 b7 (neg2 b173) b18 b124 (neg2 b60) (neg2 b84)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  exact u10x10 (d12969 v h) (neg2 b62) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)

theorem d13047 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ ¬ v 36 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : v 62 := u8x0 (d13043 v h) b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b378 : v 378 := u11x0 (d13046 v h) b33 (neg2 b36) (neg2 b62) b8 (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b393 : v 393 := u5x2 (d9719 v h) (neg2 b62) (neg2 b378) b394 b7
  have b4 : v 4 := u14x1 (d13044 v h) (neg2 b378) b508 b33 (neg2 b36) (neg2 b62) b8 (neg2 b20) b509 b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b475 : v 475 := u8x1 (d12363 v h) b1 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b587 : ¬ v 587 := u2x0 (d8460 v h) b41
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b208 : v 208 := u5x3 (d12120 v h) (neg2 b475) (neg2 b173) b206 b207
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b279 : v 279 := u8x3 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) (neg2 b69) b280 b276 b277
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b44)
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  have b380 : ¬ v 380 := u3x1 h.g26.c2296 (neg2 b443) b22
  have b588 : v 588 := u5x4 (d10228 v h) b46 (neg2 b353) (neg2 b96) b587
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  exact u3x3 h.g36.c3186 (neg2 b588) (neg2 b64) b46

theorem d13048 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 508 ∨ v 476 ∨ v 207 ∨ ¬ v 173 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d13049 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : v 62 := u8x0 (d13043 v h) b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b378 : v 378 := u11x0 (d13046 v h) b33 (neg2 b36) (neg2 b62) b8 (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : v 508 := u9x0 (d13047 v h) (neg2 b36) b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b5 : v 5 := u13x4 (d13023 v h) b544 (neg2 b508) (neg2 b36) (neg2 b34) (neg2 b378) (neg2 b20) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b4 : v 4 := u13x0 (d13018 v h) b373 b33 (neg2 b36) b123 (neg2 b378) b8 (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b475 : v 475 := u8x1 (d12363 v h) b1 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b443 : ¬ v 443 := u13x0 (d12997 v h) (neg2 b4) (neg2 b36) b35 (neg2 b34) b6 (neg2 b378) (neg2 b20) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  exact u4x4 (d8733 v h) (neg2 b475) b443 (neg2 b208) (neg2 b173)

theorem d13050 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 34 ∨ v 575 ∨ v 507 ∨ v 543 ∨ v 81 ∨ v 58 ∨ ¬ v 378 ∨ ¬ v 25 ∨ v 123 ∨ v 263 ∨ v 612 ∨ v 508 ∨ v 544 ∨ v 373 ∨ v 509 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b546 : ¬ v 546 := u16x0 (d13004 v h) b575 b81 (neg2 b25) b263 b507 b262 b612 b508 b509 (neg2 b17) (neg2 b93) (neg2 b3) b576 (neg2 b102) (neg2 b74)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  exact u3x3 h.g23.c2061 (neg2 b374) (neg2 b305) b11

theorem d13051 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 6 ∨ v 79 ∨ ¬ v 25 ∨ v 80 ∨ v 243 ∨ v 8 ∨ ¬ v 17 ∨ v 217 ∨ v 182 ∨ ¬ v 60 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d13052 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 14 ∨ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 192 ∨ v 194 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d13053 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b20 : v 20 := u8x0 (d12970 v h) b509 b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : v 62 := u8x0 (d13043 v h) b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b36 : ¬ v 36 := u8x0 (d13049 v h) b509 b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b475 : v 475 := u10x1 (d12969 v h) (neg2 b62) b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b378 : v 378 := u2x1 h.g27.c2410 (neg2 b475)
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b14 : v 14 := u12x0 (d13051 v h) b6 b79 (neg2 b25) b80 b243 b8 (neg2 b17) b217 b182 (neg2 b60) b241
  have b33 : ¬ v 33 := u9x0 (d13052 v h) (neg2 b14) b79 (neg2 b25) (neg2 b27) (neg2 b3) b192 b194 (neg2 b75)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b34 : ¬ v 34 := u21x1 (d13050 v h) b33 b575 b507 b543 b81 b58 (neg2 b378) (neg2 b25) b123 b263 b612 b508 b544 b373 b509 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b10 : ¬ v 10 := u9x0 (d13005 v h) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d13054 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 8 ∨ v 544 ∨ v 4 ∨ v 62 ∨ v 476 ∨ ¬ v 17 ∨ v 207 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b6 : v 6 := u8x2 (d12669 v h) b62 b475 b8 b544 b4 (neg2 b85) b20
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d13055 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 22 ∨ v 612 ∨ v 413 ∨ ¬ v 20 ∨ v 543 ∨ v 544 ∨ v 4 ∨ ¬ v 36 ∨ ¬ v 509 ∨ ¬ v 17 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b443 : ¬ v 443 := u3x0 h.g26.c2296 (neg2 b380) b22
  have b575 : ¬ v 575 := u3x0 h.g35.c3054 (neg2 b380) b22
  have b329 : ¬ v 329 := u10x0 (d12160 v h) b576 b543 b4 (neg2 b85) b18 b575 b544 b22 (neg2 b93)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b21 : v 21 := u10x0 (d12280 v h) b576 b444 (neg2 b299) (neg2 b614) b443 b575 (neg2 b36) (neg2 b20) (neg2 b93)
  have b546 : ¬ v 546 := u3x0 h.g31.c2742 (neg2 b365) b16
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  exact u6x6 (d10139 v h) b10 (neg2 b299) b546 b544 b543 (neg2 b85)

theorem d13056 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 475 ∨ ¬ v 20 ∨ v 8 ∨ v 33 ∨ v 4 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b373 : v 373 := u13x1 (d13018 v h) b4 b33 (neg2 b36) b123 (neg2 b378) b8 (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u12x0 (d13017 v h) b4 b33 (neg2 b36) b123 (neg2 b378) b8 (neg2 b20) b476 (neg2 b102) (neg2 b60) (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b380 : ¬ v 380 := u19x0 (d13055 v h) b22 b612 b413 (neg2 b20) b543 b544 b4 (neg2 b36) (neg2 b509) (neg2 b17) (neg2 b93) (neg2 b3) (neg2 b85) b576 b444 b18 (neg2 b102) (neg2 b73)
  have b78 : ¬ v 78 := u2x1 h.g30.c2655 b380
  have b82 : ¬ v 82 := u2x1 h.g30.c2659 b380
  have b83 : ¬ v 83 := u2x1 h.g30.c2660 b380
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13057 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ ¬ v 20 ∨ v 8 ∨ v 33 ∨ v 4 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u14x0 (d13056 v h) b475 (neg2 b20) b8 b33 b4 (neg2 b378) (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b373 : v 373 := u7x4 (d12913 v h) b414 b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u3x3 h.g39.c3458 (neg2 b614) (neg2 b353) b38

theorem d13058 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 33 ∨ v 4 ∨ v 62 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b20 : v 20 := u14x0 (d13054 v h) b8 b544 b4 b62 b476 (neg2 b17) b207 (neg2 b173) (neg2 b3) (neg2 b85) b576 b444 b206
  have b475 : v 475 := u13x0 (d13057 v h) (neg2 b20) b8 b33 b4 (neg2 b378) (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b208 : v 208 := u5x3 (d12120 v h) (neg2 b475) (neg2 b173) b206 b207
  have b443 : v 443 := u4x1 (d8733 v h) (neg2 b475) (neg2 b208) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b10 : ¬ v 10 := u9x0 (d13005 v h) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b63 : ¬ v 63 := u7x0 (d11698 v h) b543 b411 b10 (neg2 b299) b4 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : v 21 := u3x2 h.g26.c2295 (neg2 b443) (neg2 b379)
  have b29 : v 29 := u3x2 h.g27.c2421 (neg2 b475) (neg2 b379)
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d13059 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 4 ∨ v 62 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b8 : v 8 := u11x0 (d13058 v h) b33 b4 b62 (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b614 : ¬ v 614 := u10x3 (d12786 v h) b576 b444 (neg2 b378) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  exact u5x5 (d9724 v h) b59 (neg2 b381) b406 b405 b13

theorem d13060 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 62 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b33 : v 33 := u10x0 (d13059 v h) b4 b62 (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  exact u14x14 (d13054 v h) b20 b8 b544 b4 b62 b476 (neg2 b17) b207 (neg2 b173) (neg2 b3) (neg2 b85) b576 b444 b206

theorem d13061 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 378 ∨ ¬ v 509 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b79 : ¬ v 79 := u3x1 h.g16.c1443 (neg2 b295) b20
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d13062 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 575 ∨ ¬ v 34 ∨ v 22 ∨ ¬ v 59 ∨ v 443 ∨ ¬ v 4 ∨ ¬ v 509 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b34)
  have b335 : ¬ v 335 := u9x0 (d11996 v h) b1 b22 b5 b576 b575 b19 (neg2 b84) (neg2 b59)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d13063 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 6 ∨ v 22 ∨ v 540 ∨ v 443 ∨ v 544 ∨ v 543 ∨ ¬ v 4 ∨ v 539 ∨ ¬ v 299 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 444 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b9 : v 9 := u6x0 (d10133 v h) (neg2 b299) b542 b540 b539 (neg2 b84)
  exact u4x4 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d13064 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 373 ∨ v 443 ∨ v 544 ∨ v 543 ∨ ¬ v 20 ∨ ¬ v 4 ∨ v 539 ∨ ¬ v 36 ∨ ¬ v 509 ∨ ¬ v 17 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b575 : ¬ v 575 := u3x0 h.g35.c3054 (neg2 b380) b22
  have b6 : ¬ v 6 := u14x0 (d13062 v h) b575 (neg2 b34) b22 (neg2 b59) b443 (neg2 b4) (neg2 b509) (neg2 b17) (neg2 b3) (neg2 b2) b576 b444 (neg2 b84)
  have b445 : v 445 := u14x0 (d13063 v h) b6 b22 b540 b443 b544 b543 (neg2 b4) b539 (neg2 b299) (neg2 b85) (neg2 b2) b444 (neg2 b84)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  exact u3x3 h.g35.c3079 (neg2 b578) (neg2 b353) b22

theorem d13065 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 443 ∨ v 544 ∨ v 123 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 4 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 509 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b34 : ¬ v 34 := u19x0 (d13064 v h) (neg2 b38) (neg2 b373) b443 b544 b543 (neg2 b20) (neg2 b4) b539 (neg2 b36) (neg2 b509) (neg2 b17) (neg2 b93) (neg2 b3) (neg2 b85) (neg2 b2) b576 b444 (neg2 b84)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b64 : ¬ v 64 := u10x1 (d12988 v h) b414 (neg2 b4) b413 b411 (neg2 b378) b7 (neg2 b2) (neg2 b137) (neg2 b69)
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b575 : ¬ v 575 := u3x0 h.g35.c3054 (neg2 b380) b22
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b21 : v 21 := u10x0 (d12280 v h) b576 b444 (neg2 b299) (neg2 b614) b443 b575 (neg2 b36) (neg2 b20) (neg2 b93)
  have b546 : ¬ v 546 := u3x0 h.g31.c2742 (neg2 b365) b16
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  exact u6x6 (d10139 v h) b10 (neg2 b299) b546 b544 b543 (neg2 b85)

theorem d13066 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 544 ∨ ¬ v 208 ∨ v 475 ∨ v 8 ∨ v 62 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u9x0 (d13061 v h) (neg2 b378) (neg2 b509) b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b4 : v 4 := u9x0 (d13060 v h) b62 (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b373 : ¬ v 373 := u15x0 (d13065 v h) b443 b544 b123 b8 (neg2 b20) (neg2 b4) (neg2 b378) (neg2 b36) (neg2 b509) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b5 : v 5 := u20x6 (d13039 v h) b443 (neg2 b414) b544 b373 (neg2 b4) (neg2 b208) b543 (neg2 b378) b476 (neg2 b17) b7 (neg2 b173) (neg2 b3) (neg2 b85) (neg2 b2) b576 b444 b18 (neg2 b84)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d13067 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 297 ∨ v 123 ∨ v 345 ∨ v 475 ∨ v 8 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 36 ∨ v 476 ∨ v 7 ∨ v 148 ∨ v 18 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13068 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 64 ∨ v 411 ∨ ¬ v 4 ∨ ¬ v 378 ∨ ¬ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u10x10 (d12988 v h) b414 (neg2 b64) (neg2 b4) b413 b411 (neg2 b378) b7 (neg2 b2) (neg2 b137) (neg2 b69)

theorem d13069 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 34 ∨ ¬ v 64 ∨ v 123 ∨ v 33 ∨ ¬ v 2 ∨ v 124 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d13070 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 475 ∨ v 8 ∨ v 62 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u9x0 (d13061 v h) (neg2 b378) (neg2 b509) b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b4 : v 4 := u9x0 (d13060 v h) b62 (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b443 : ¬ v 443 := u16x0 (d13067 v h) b297 b123 b345 b475 b8 b33 (neg2 b20) (neg2 b36) b476 b7 b148 b18 b124 (neg2 b60) (neg2 b84)
  have b544 : v 544 := u13x1 (d13066 v h) b443 (neg2 b208) b475 b8 b62 (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b34 : v 34 := u10x0 (d13068 v h) (neg2 b64) b411 (neg2 b4) (neg2 b378) (neg2 b509) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b373 : ¬ v 373 := u8x0 (d13069 v h) (neg2 b34) (neg2 b64) b123 b33 (neg2 b2) b124 (neg2 b75)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b334 : v 334 := u6x1 (d10070 v h) b90 b331 (neg2 b329) b333 b330
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b50 : ¬ v 50 := u4x2 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b52)
  have b169 : ¬ v 169 := u2x0 h.g10.c862 (neg2 b104)
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  exact u2x2 h.g10.c857 (neg2 b167) b54

theorem d13071 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 546 ∨ ¬ v 477 ∨ v 33 ∨ v 1 ∨ ¬ v 4 ∨ v 539 ∨ ¬ v 509 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b15 : v 15 := u3x2 h.g31.c2701 (neg2 b542) (neg2 b365)
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  exact u4x4 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4) (neg2 b16)

theorem d13072 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ v 413 ∨ ¬ v 477 ∨ v 33 ∨ ¬ v 4 ∨ ¬ v 378 ∨ ¬ v 509 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 102 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b59 : ¬ v 59 := u12x0 (d13071 v h) (neg2 b546) (neg2 b477) b33 b1 (neg2 b4) b539 (neg2 b509) b7 (neg2 b2) (neg2 b102) (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d13073 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ v 8 ∨ v 62 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : v 20 := u9x0 (d13061 v h) (neg2 b378) (neg2 b509) b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u9x0 (d13060 v h) b62 (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : ¬ v 208 := u11x0 (d13070 v h) b475 b8 b62 (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b546 : ¬ v 546 := u12x0 (d13072 v h) b413 (neg2 b477) b33 (neg2 b4) (neg2 b378) (neg2 b509) b7 (neg2 b2) (neg2 b137) (neg2 b102) (neg2 b69)
  have b544 : v 544 := u6x3 (d10136 v h) b8 (neg2 b293) b546 b543 (neg2 b85)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b414 : v 414 := u10x0 (d12988 v h) (neg2 b64) (neg2 b4) b413 b411 (neg2 b378) b7 (neg2 b2) (neg2 b137) (neg2 b69)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b59 : ¬ v 59 := u5x4 (d11868 v h) b1 b542 b305 (neg2 b84)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d13074 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 299 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b208 : v 208 := u5x3 (d12120 v h) (neg2 b475) (neg2 b173) b206 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b10 : ¬ v 10 := u9x0 (d13005 v h) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b304 : ¬ v 304 := u3x0 h.g17.c1508 (neg2 b99) b10
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  exact u9x9 (d12716 v h) (neg2 b475) (neg2 b17) b304 (neg2 b299) (neg2 b29) (neg2 b3) (neg2 b85) (neg2 b93) b300

theorem d13075 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b20 : v 20 := u9x0 (d13061 v h) (neg2 b378) (neg2 b509) b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u9x0 (d13074 v h) (neg2 b20) (neg2 b36) (neg2 b299) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  exact u10x10 (d13073 v h) b475 b8 b62 (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)

theorem d13076 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u8x0 (d13075 v h) (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b20 : v 20 := u9x0 (d13061 v h) (neg2 b378) (neg2 b509) b476 (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b475 : ¬ v 475 := u9x0 (d13074 v h) (neg2 b20) (neg2 b36) (neg2 b299) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : v 4 := u13x4 (d13057 v h) b475 (neg2 b20) b8 b33 (neg2 b378) (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  exact u4x4 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3) (neg2 b4)

theorem d13077 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 475 ∨ ¬ v 62 ∨ v 476 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  exact u10x10 (d12969 v h) (neg2 b62) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)

theorem d13078 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b62 : v 62 := u8x0 (d13075 v h) (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b378 : ¬ v 378 := u8x0 (d13076 v h) (neg2 b36) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b20 : v 20 := u8x0 (d13077 v h) b475 (neg2 b62) b476 b7 b18 (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  exact u11x11 (d13046 v h) b378 b33 (neg2 b36) (neg2 b62) b8 (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)

theorem d13079 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 341 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : ¬ v 36 := u7x0 (d13078 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b81 : ¬ v 81 := u3x1 h.g20.c1817 (neg2 b343) b36
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b540 : v 540 := u8x0 (d12541 v h) b542 (neg2 b40) (neg2 b37) (neg2 b317) b539 (neg2 b299) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b15 : ¬ v 15 := u10x1 (d12984 v h) (neg2 b1) b81 b257 b253 (neg2 b17) b258 (neg2 b3) b252 (neg2 b60)
  have b9 : ¬ v 9 := u4x0 h.g1.c107 (neg2 b11) (neg2 b37) (neg2 b38)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  exact u6x6 (d9880 v h) b81 (neg2 b57) b248 b249 b9 b247

theorem d13080 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 33 ∨ v 78 ∨ v 602 ∨ v 546 ∨ v 543 ∨ v 599 ∨ ¬ v 509 ∨ ¬ v 17 ∨ v 148 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b600 : ¬ v 600 := u3x0 h.g37.c3315 (neg2 b60) b4
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b99 : ¬ v 99 := u6x4 (d10248 v h) b12 (neg2 b305) b602 b600 b599
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  exact u2x2 h.g9.c805 (neg2 b149) b99

theorem d13081 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b36 : ¬ v 36 := u7x0 (d13078 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b599 : ¬ v 599 := u3x0 h.g37.c3308 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b602 : ¬ v 602 := u3x0 h.g37.c3333 (neg2 b341) b8
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b78 : ¬ v 78 := u3x1 h.g20.c1814 (neg2 b343) b8
  have b33 : v 33 := u9x0 (d13079 v h) (neg2 b341) (neg2 b378) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : v 4 := u14x0 (d13080 v h) (neg2 b33) b78 b602 b546 b543 b599 (neg2 b509) (neg2 b17) b148 (neg2 b3) (neg2 b85) b18 (neg2 b60)
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b64 : ¬ v 64 := u10x1 (d13068 v h) b34 b411 (neg2 b4) (neg2 b378) (neg2 b509) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  exact u8x8 (d12541 v h) b540 b542 (neg2 b40) (neg2 b37) (neg2 b317) b539 (neg2 b299) (neg2 b84)

theorem d13082 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 475 ∨ v 36 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b14 : v 14 := u12x0 (d13051 v h) b6 b79 (neg2 b25) b80 b243 b8 (neg2 b17) b217 b182 (neg2 b60) b241
  have b33 : ¬ v 33 := u9x0 (d13052 v h) (neg2 b14) b79 (neg2 b25) (neg2 b27) (neg2 b3) b192 b194 (neg2 b75)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b10 : ¬ v 10 := u9x0 (d13005 v h) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b29 : v 29 := u6x4 (d9893 v h) b81 (neg2 b74) b264 b262 b263
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d13083 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 36 ∨ ¬ v 69 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u7x0 (d13082 v h) (neg2 b475) b36 (neg2 b17) (neg2 b102) (neg2 b60) (neg2 b69)
  exact u2x2 (d8420 v h) b25 (neg2 b475)

theorem d13084 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b509 : v 509 := u7x0 (d13053 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d13078 v h) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u6x0 (d13083 v h) b36 (neg2 b69) (neg2 b17) (neg2 b102) (neg2 b60)
  have b62 : ¬ v 62 := u10x0 (d12969 v h) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  exact u8x8 (d13081 v h) (neg2 b341) (neg2 b378) b476 (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)

theorem d13085 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 443 ∨ v 575 ∨ v 411 ∨ v 8 ∨ ¬ v 62 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g35.c3076 (neg2 b578) (neg2 b335) b19

theorem d13086 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 507 ∨ v 8 ∨ v 509 ∨ ¬ v 378 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 62 ∨ ¬ v 17 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b19 : v 19 := u10x0 (d13085 v h) b443 b575 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b4 : v 4 := u12x2 (d12993 v h) b443 b544 b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b87 : ¬ v 87 := u4x0 (d7132 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b26) (neg2 b29)
  have b414 : v 414 := u13x0 (d12995 v h) b443 b544 (neg2 b4) b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  exact u2x2 h.g14.c1218 (neg2 b253) b14

theorem d13087 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 4 ∨ v 507 ∨ v 8 ∨ v 509 ∨ ¬ v 378 ∨ ¬ v 62 ∨ ¬ v 85 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  exact u12x12 (d12964 v h) (neg2 b378) b507 b509 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)

theorem d13088 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 34 ∨ ¬ v 20 ∨ v 33 ∨ ¬ v 36 ∨ ¬ v 26 ∨ ¬ v 476 ∨ v 7 ∨ ¬ v 173 ∨ v 444 ∨ v 124 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c431 (neg2 b26) (neg2 b34) (neg2 b38)
  have b380 : ¬ v 380 := u3x1 h.g26.c2296 (neg2 b443) b22
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  exact u2x2 h.g30.c2653 b380 b64

theorem d13089 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 149 ∨ v 4 ∨ ¬ v 20 ∨ v 33 ∨ v 8 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b6 : v 6 := u12x4 (d12993 v h) b443 b544 b4 b373 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b575 : v 575 := u10x2 (d13085 v h) b19 b443 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  exact u2x2 h.g8.c692 (neg2 b123) b91

theorem d13090 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 33 ∨ v 8 ∨ v 509 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b20 : v 20 := u13x0 (d13086 v h) b507 b8 b509 (neg2 b378) (neg2 b26) b80 (neg2 b62) (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b34 : v 34 := u10x0 (d13087 v h) b4 b507 b8 b509 (neg2 b378) (neg2 b62) (neg2 b85) (neg2 b102) (neg2 b60)
  have b208 : ¬ v 208 := u12x0 (d13088 v h) (neg2 b34) (neg2 b20) b33 (neg2 b36) (neg2 b26) (neg2 b476) b7 (neg2 b173) b444 b124 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b443 : v 443 := u13x0 (d13089 v h) b149 b4 (neg2 b20) b33 b8 (neg2 b378) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d13091 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 25 ∨ ¬ v 20 ∨ v 33 ∨ v 509 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 476 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b34 : ¬ v 34 := u12x1 (d13088 v h) (neg2 b208) (neg2 b20) b33 (neg2 b36) (neg2 b26) (neg2 b476) b7 (neg2 b173) b444 b124 (neg2 b75)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d13093 (v : Nat → Prop) (h : Inputs v) : v 147 ∨ v 443 ∨ v 149 ∨ ¬ v 4 ∨ ¬ v 20 ∨ v 8 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b147 : ¬ v 147 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b79 : ¬ v 79 := u6x0 (d9813 v h) (neg2 b73) b149 b147 b148 b18
  have b575 : ¬ v 575 := u2x0 h.g34.c3043 (neg2 b78)
  have b19 : v 19 := u10x0 (d13085 v h) b443 b575 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b414 : v 414 := u13x0 (d12995 v h) b443 b544 (neg2 b4) b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  exact u3x3 h.g26.c2314 (neg2 b445) (neg2 b311) b23

theorem d13094 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 443 ∨ ¬ v 4 ∨ v 411 ∨ v 8 ∨ ¬ v 26 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 93 ∨ ¬ v 3 ∨ v 576 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b26)
  have b575 : v 575 := u10x2 (d13085 v h) b19 b443 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  exact u2x2 h.g26.c2275 b377 b61

theorem d13095 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 149 ∨ ¬ v 4 ∨ ¬ v 20 ∨ v 8 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b147 : v 147 := u13x0 (d13093 v h) b443 b149 (neg2 b4) (neg2 b20) b8 (neg2 b378) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b6 : ¬ v 6 := u13x0 (d13094 v h) b443 (neg2 b4) b411 b8 (neg2 b26) (neg2 b476) (neg2 b17) (neg2 b93) (neg2 b3) b576 b444 b18
  have b414 : v 414 := u13x0 (d12995 v h) b443 b544 (neg2 b4) b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10141 v h) b6 (neg2 b287) b546 b544 b543 (neg2 b85)

theorem d13096 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 8 ∨ v 509 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b20 : v 20 := u13x0 (d13086 v h) b507 b8 b509 (neg2 b378) (neg2 b26) b80 (neg2 b62) (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  have b4 : v 4 := u11x0 (d13090 v h) b33 b8 b509 (neg2 b378) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b25 : ¬ v 25 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b26)
  have b208 : ¬ v 208 := u12x0 (d13091 v h) b25 (neg2 b20) b33 b509 (neg2 b378) (neg2 b36) (neg2 b476) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b443 : v 443 := u12x0 (d13095 v h) b149 (neg2 b4) (neg2 b20) b8 (neg2 b378) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b323 : ¬ v 323 := u7x1 (d4624 v h) b1 b325 (neg2 b84) b328 b324 (neg2 b91)
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b393 : v 393 := u5x2 (d9719 v h) (neg2 b62) (neg2 b378) b394 b7
  exact u2x2 h.g23.c2098 (neg2 b393) b275

theorem d13097 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 509 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b33 : v 33 := u10x0 (d13096 v h) b8 b509 (neg2 b378) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : v 507 := u13x1 (d13086 v h) b20 b8 b509 (neg2 b378) (neg2 b26) b80 (neg2 b62) (neg2 b17) b7 b18 (neg2 b60) (neg2 b69)
  exact u5x5 (d10324 v h) (neg2 b476) (neg2 b507) b208 b207 b206

theorem d13098 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ ¬ v 378 ∨ v 373 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 137 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g35.c3076 (neg2 b578) (neg2 b335) b19

theorem d13099 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ v 6 ∨ ¬ v 29 ∨ v 184 ∨ ¬ v 8 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 476 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b543 : v 543 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b79 : ¬ v 79 := u2x1 h.g31.c2706 (neg2 b543)
  have b377 : ¬ v 377 := u3x1 h.g31.c2713 (neg2 b543) b6
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  exact u11x11 (d12208 v h) b373 (neg2 b378) b7 (neg2 b137) b37 b33 b612 b508 b34 (neg2 b102) (neg2 b69)

theorem d13100 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 543 ∨ v 6 ∨ v 443 ∨ ¬ v 378 ∨ v 373 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  exact u12x12 (d12993 v h) b443 b544 b4 b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)

theorem d13101 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b8 : v 8 := u9x0 (d13097 v h) b509 (neg2 b378) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b19 : v 19 := u11x0 (d13098 v h) b20 (neg2 b378) b373 b7 (neg2 b93) b576 b444 (neg2 b137) b18 (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b543 : ¬ v 543 := u12x0 (d13099 v h) b6 (neg2 b29) b184 (neg2 b8) (neg2 b378) (neg2 b36) (neg2 b476) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : v 4 := u10x0 (d13100 v h) b543 b6 b443 (neg2 b378) b373 b7 b18 (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g2.c233 (neg2 b4) (neg2 b8) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b26) (neg2 b29)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u7x7 (d12913 v h) b414 b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)

theorem d13103 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b509 : v 509 := u8x0 (d13101 v h) (neg2 b378) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b394 : v 394 := u5x3 (d9719 v h) (neg2 b62) (neg2 b378) b393 b7
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b334 : v 334 := u6x1 (d10070 v h) b90 b331 (neg2 b329) b333 b330
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b34 : v 34 := u3x2 h.g19.c1748 (neg2 b334) (neg2 b102)
  have b208 : ¬ v 208 := u12x0 (d13088 v h) (neg2 b34) (neg2 b20) b33 (neg2 b36) (neg2 b26) (neg2 b476) b7 (neg2 b173) b444 b124 (neg2 b75)
  have b50 : ¬ v 50 := u4x2 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b52)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b620 : ¬ v 620 := u3x0 h.g39.c3521 (neg2 b60) b50
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b317 : v 317 := u4x0 (d10287 v h) (neg2 b104) b620 b619
  have b37 : ¬ v 37 := u4x1 h.g6.c551 (neg2 b36) (neg2 b52) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b81 : ¬ v 81 := u7x1 (d10534 v h) (neg2 b299) b37 b241 b614 b242 b586
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d13104 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b509 : v 509 := u8x0 (d13101 v h) (neg2 b378) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b20 : ¬ v 20 := u8x0 (d13103 v h) (neg2 b378) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b1 : v 1 := u3x2 h.g31.c2695 (neg2 b542) (neg2 b323)
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d13105 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 34 ∨ v 414 ∨ v 19 ∨ v 443 ∨ v 280 ∨ v 12 ∨ ¬ v 29 ∨ v 243 ∨ v 8 ∨ v 277 ∨ v 373 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b30 : ¬ v 30 := u4x1 h.g5.c431 (neg2 b26) (neg2 b34) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  have b413 : v 413 := u7x1 (d11073 v h) b414 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b575 : v 575 := u10x2 (d13085 v h) b19 b443 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b286 : v 286 := u6x2 (d12178 v h) (neg2 b281) b285 (neg2 b137) (neg2 b60) (neg2 b69)
  have b279 : v 279 := u8x3 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) (neg2 b69) b280 b276 b277
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b103 : v 103 := u2x1 h.g15.c1371 (neg2 b286)
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d13106 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 414 ∨ v 19 ∨ v 443 ∨ v 33 ∨ v 12 ∨ ¬ v 29 ∨ v 189 ∨ v 243 ∨ v 8 ∨ v 378 ∨ v 373 ∨ ¬ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b38 : ¬ v 38 := u16x0 (d13105 v h) (neg2 b34) b414 b19 b443 b280 b12 (neg2 b29) b243 b8 b277 b373 (neg2 b476) b18 (neg2 b60) (neg2 b69)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d13107 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 19 ∨ v 443 ∨ v 33 ∨ v 12 ∨ ¬ v 22 ∨ ¬ v 29 ∨ v 189 ∨ v 507 ∨ v 243 ∨ v 8 ∨ v 509 ∨ v 378 ∨ v 373 ∨ ¬ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b34 : ¬ v 34 := u16x0 (d13106 v h) b414 b19 b443 b33 b12 (neg2 b29) b189 b243 b8 b378 b373 (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b411 : v 411 := u5x4 (d10422 v h) (neg2 b62) b8 b414 b413
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b380 : ¬ v 380 := u3x1 h.g24.c2170 (neg2 b411) b12
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : ¬ v 287 := u6x1 (d10203 v h) b19 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d13108 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 443 ∨ v 33 ∨ v 12 ∨ ¬ v 22 ∨ ¬ v 29 ∨ v 189 ∨ v 507 ∨ v 243 ∨ v 8 ∨ v 509 ∨ v 378 ∨ v 540 ∨ v 373 ∨ ¬ v 476 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b414 : v 414 := u18x0 (d13107 v h) b19 b443 b33 b12 (neg2 b22) (neg2 b29) b189 b507 b243 b8 b509 b378 b373 (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b575 : v 575 := u8x3 (d11247 v h) (neg2 b329) b19 b443 (neg2 b93) b576 b444 b18
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b539 : ¬ v 539 := u5x4 (d11215 v h) (neg2 b3) b9 (neg2 b22) b413
  have b5 : v 5 := u6x0 (d10129 v h) (neg2 b287) b542 b540 b539 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  exact u3x3 h.g27.c2429 (neg2 b476) (neg2 b61) b27

theorem d13109 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 34 ∨ v 100 ∨ v 79 ∨ ¬ v 26 ∨ v 187 ∨ ¬ v 2 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d13110 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 19 ∨ v 33 ∨ ¬ v 22 ∨ v 378 ∨ v 192 ∨ v 194 ∨ v 124 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d13111 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 33 ∨ v 20 ∨ v 8 ∨ v 509 ∨ v 378 ∨ v 540 ∨ v 373 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b507 : ¬ v 507 := u5x1 (d10324 v h) (neg2 b476) b208 b207 b206
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b19 : v 19 := u18x0 (d13108 v h) b443 b33 b12 (neg2 b22) (neg2 b29) b189 b507 b243 b8 b509 b378 b540 b373 (neg2 b476) (neg2 b102) (neg2 b60) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : v 39 := u9x0 (d13110 v h) (neg2 b19) b33 (neg2 b22) b378 b192 b194 b124 (neg2 b75)
  have b34 : ¬ v 34 := u9x1 (d13109 v h) (neg2 b39) b100 b79 (neg2 b26) b187 (neg2 b2) (neg2 b60) b177
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b35 : ¬ v 35 := u4x2 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b38)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b414 : ¬ v 414 := u5x2 (d12463 v h) b508 b507 b509 (neg2 b614)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b10 : v 10 := u7x2 (d11822 v h) b546 b12 b414 (neg2 b287) b6 (neg2 b85)
  exact u4x4 h.g3.c248 (neg2 b10) (neg2 b14) (neg2 b37) (neg2 b39)

theorem d13112 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 100 ∨ v 79 ∨ ¬ v 26 ∨ v 192 ∨ v 187 ∨ ¬ v 2 ∨ v 194 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b39 : ¬ v 39 := u9x0 (d13109 v h) (neg2 b34) b100 b79 (neg2 b26) b187 (neg2 b2) (neg2 b60) b177
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26) (neg2 b31)

theorem d13113 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 8 ∨ v 509 ∨ v 378 ∨ v 540 ∨ v 373 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b507 : ¬ v 507 := u5x1 (d10324 v h) (neg2 b476) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b34 : ¬ v 34 := u10x0 (d13112 v h) b100 b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b411 : v 411 := u5x4 (d10422 v h) (neg2 b62) b8 b414 b413
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b539 : ¬ v 539 := u5x4 (d11215 v h) (neg2 b3) b9 (neg2 b22) b413
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b380 : ¬ v 380 := u3x1 h.g24.c2170 (neg2 b411) b12
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b299 : ¬ v 299 := u6x2 (d11689 v h) b9 (neg2 b347) b540 b539 (neg2 b84)
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b33 : v 33 := u13x1 (d13111 v h) b443 b20 b8 b509 b378 b540 b373 (neg2 b476) (neg2 b17) (neg2 b102) (neg2 b60) (neg2 b69)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b518 : v 518 := u5x4 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b530 : v 530 := u5x4 (d9991 v h) (neg2 b64) b379 b38 b529
  have b54 : ¬ v 54 := u4x3 h.g5.c487 (neg2 b26) (neg2 b30) (neg2 b50)
  exact u2x2 h.g30.c2629 (neg2 b530) b54

theorem d13114 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 33 ∨ ¬ v 20 ∨ v 8 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 476 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b34 : ¬ v 34 := u12x1 (d13088 v h) (neg2 b208) (neg2 b20) b33 (neg2 b36) (neg2 b26) (neg2 b476) b7 (neg2 b173) b444 b124 (neg2 b75)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u5x5 (d10422 v h) (neg2 b62) b8 b414 b413 b411

theorem d13115 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b378 : ¬ v 378 := u7x0 (d13104 v h) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b20 : v 20 := u11x0 (d13113 v h) b8 b509 b378 b540 b373 (neg2 b476) (neg2 b17) (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b208 : ¬ v 208 := u11x0 (d13114 v h) b33 (neg2 b20) b8 b509 (neg2 b36) (neg2 b476) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b34 : ¬ v 34 := u4x2 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u7x7 (d10092 v h) b9 (neg2 b84) b352 (neg2 b347) b349 b351 b348

theorem d13116 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 347 ∨ v 9 ∨ ¬ v 8 ∨ v 349 ∨ ¬ v 36 ∨ ¬ v 17 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 102 ∨ v 348 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  exact u7x7 (d10092 v h) b9 (neg2 b84) b352 (neg2 b347) b349 b351 b348

theorem d13117 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : ¬ v 378 := u7x0 (d13104 v h) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b8 : v 8 := u8x0 (d13115 v h) b509 (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b34 : ¬ v 34 := u10x0 (d13112 v h) b100 b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b10 : ¬ v 10 := u12x0 (d13116 v h) (neg2 b347) b9 (neg2 b8) b349 (neg2 b36) (neg2 b17) (neg2 b93) (neg2 b3) (neg2 b102) b348 (neg2 b84)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b411 : v 411 := u5x4 (d10426 v h) (neg2 b63) b10 b414 b413
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b539 : ¬ v 539 := u5x4 (d11215 v h) (neg2 b3) b9 (neg2 b22) b413
  have b380 : ¬ v 380 := u3x1 h.g24.c2170 (neg2 b411) b12
  have b299 : ¬ v 299 := u6x2 (d11689 v h) b9 (neg2 b347) b540 b539 (neg2 b84)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b518 : v 518 := u5x4 (d9979 v h) (neg2 b60) b379 b34 b517
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b53 : ¬ v 53 := u4x3 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b50)
  have b352 : v 352 := u7x2 (d10092 v h) b9 (neg2 b84) (neg2 b347) b349 b351 b348
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  exact u2x2 h.g21.c1878 (neg2 b352) b104

theorem d13119 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : v 509 := u7x0 (d13117 v h) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b378 : ¬ v 378 := u7x0 (d13104 v h) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b34 : ¬ v 34 := u12x1 (d13088 v h) (neg2 b208) (neg2 b20) b33 (neg2 b36) (neg2 b26) (neg2 b476) b7 (neg2 b173) b444 b124 (neg2 b75)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b327 : v 327 := u7x2 (d12103 v h) (neg2 b323) (neg2 b137) (neg2 b69) b328 b324 b325
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b25 : v 25 := u3x2 h.g19.c1695 (neg2 b327) (neg2 b94)
  have b4 : v 4 := u7x0 (d10071 v h) (neg2 b85) b334 b331 (neg2 b329) b333 b330
  exact u4x4 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25) (neg2 b26)

theorem d13120 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u7x0 (d13104 v h) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b509 : v 509 := u7x0 (d13117 v h) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : ¬ v 208 := u7x0 (d13119 v h) (neg2 b36) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b303 : v 303 := u7x5 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b304
  have b21 : v 21 := u3x2 h.g17.c1502 (neg2 b303) (neg2 b93)
  have b91 : ¬ v 91 := u3x1 h.g17.c1500 (neg2 b303) b9
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d13127 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 33 ∨ v 411 ∨ v 79 ∨ v 8 ∨ ¬ v 26 ∨ ¬ v 62 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u5x5 (d10422 v h) (neg2 b62) b8 b414 b413 b411

theorem d13128 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 411 ∨ v 8 ∨ ¬ v 62 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u5x2 (d10422 v h) (neg2 b62) b8 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b4 : v 4 := u7x0 (d10071 v h) (neg2 b85) b334 b331 (neg2 b329) b333 b330
  have b90 : v 90 := u6x0 (d10070 v h) b334 b331 (neg2 b329) b333 b330
  exact u4x4 (d9413 v h) (neg2 b90) (neg2 b4) (neg2 b69) (neg2 b137)

theorem d13129 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b476 : v 476 := u6x0 (d13084 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b36 : ¬ v 36 := u6x0 (d13120 v h) (neg2 b17) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b34 : v 34 := u7x0 (d13128 v h) b411 b8 (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b33 : ¬ v 33 := u10x1 (d13127 v h) (neg2 b34) b411 b79 b8 (neg2 b26) (neg2 b62) (neg2 b102) (neg2 b60) (neg2 b69)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b23 : ¬ v 23 := u4x1 h.g4.c362 (neg2 b22) (neg2 b38) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b381 : ¬ v 381 := u3x1 h.g26.c2297 (neg2 b443) b23
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  exact u2x2 h.g33.c2950 b381 b65

theorem d13130 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 123 ∨ v 475 ∨ ¬ v 20 ∨ ¬ v 94 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 26 ∨ v 33 ∨ v 509 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b584 : ¬ v 584 := u3x0 h.g36.c3140 (neg2 b59) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b365 : ¬ v 365 := u5x1 (d10123 v h) b40 b509 b508 b507
  have b598 : ¬ v 598 := u2x0 h.g37.c3288 b365
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b21 : v 21 := u13x2 (d12284 v h) b509 b7 b614 b33 (neg2 b378) b17 b612 b508 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b95 : ¬ v 95 := u6x3 (d10222 v h) b40 (neg2 b317) b586 b584 b583
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b15 : ¬ v 15 := u4x1 h.g0.c53 (neg2 b9) (neg2 b21) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g23.c2055 (neg2 b373) b15
  have b596 : ¬ v 596 := u2x0 h.g37.c3271 b66
  have b293 : ¬ v 293 := u6x1 (d10242 v h) b7 (neg2 b98) b595 b596 b598
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  exact u6x6 (d10210 v h) b32 (neg2 b317) b582 b579 (neg2 b94) b580

theorem d13131 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 596 ∨ ¬ v 98 ∨ v 1 ∨ v 373 ∨ v 297 ∨ v 475 ∨ ¬ v 378 ∨ v 476 ∨ v 7 ∨ v 294 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inl z))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b293 : ¬ v 293 := u8x2 (d12839 v h) b7 b375 b373 b298 b297 b294 (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b598 : v 598 := u5x4 (d10485 v h) (neg2 b275) b1 (neg2 b98) b596
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  exact u3x3 h.g37.c3292 (neg2 b598) (neg2 b341) b7

theorem d13132 (v : Nat → Prop) (h : Inputs v) : v 596 ∨ ¬ v 98 ∨ v 1 ∨ v 373 ∨ v 297 ∨ v 475 ∨ ¬ v 378 ∨ v 476 ∨ v 7 ∨ v 294 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b596 : ¬ v 596 := fun z => rejected (Or.inl z)
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b375 : v 375 := u12x0 (d13131 v h) b596 (neg2 b98) b1 b373 b297 b475 (neg2 b378) b476 b7 b294 (neg2 b84)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3289 (neg2 b323) b1
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : ¬ v 293 := u6x1 (d10242 v h) b7 (neg2 b98) b595 b596 b598
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13133 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 373 ∨ v 297 ∨ v 123 ∨ v 475 ∨ ¬ v 20 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b596 : v 596 := u11x0 (d13132 v h) (neg2 b98) b1 b373 b297 b475 (neg2 b378) b476 b7 b294 (neg2 b84)
  have b66 : v 66 := u2x1 h.g37.c3271 (neg2 b596)
  have b11 : v 11 := u3x2 h.g37.c3278 (neg2 b596) (neg2 b64)
  have b508 : ¬ v 508 := u3x0 h.g29.c2559 (neg2 b66) b40
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b365 : ¬ v 365 := u5x1 (d10123 v h) b40 b509 b508 b507
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b37 : v 37 := u11x4 (d12208 v h) b373 (neg2 b378) b7 (neg2 b137) b33 b612 b508 b34 (neg2 b102) (neg2 b69)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  exact u13x13 (d12284 v h) b509 b7 b21 b614 b33 (neg2 b378) b17 b612 b508 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b102)

theorem d13134 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 8 ∨ v 544 ∨ v 4 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 378 ∨ v 280 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 137 ∨ v 18 ∨ v 276 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b277 : v 277 := u8x7 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b82 : v 82 := u2x1 h.g15.c1304 (neg2 b277)
  have b543 : v 543 := u12x5 (d12993 v h) b443 b544 b4 b373 b6 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  exact u2x2 h.g31.c2709 (neg2 b543) (neg2 b82)

theorem d13135 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 26 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b373 : ¬ v 373 := u16x0 (d13130 v h) b123 b475 (neg2 b20) (neg2 b94) (neg2 b378) (neg2 b36) b26 b33 b509 b17 b7 (neg2 b93) (neg2 b102) (neg2 b60) b241
  have b1 : v 1 := u15x0 (d13133 v h) b373 b297 b123 b475 (neg2 b20) (neg2 b378) (neg2 b36) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b8 : v 8 := u13x6 (d13018 v h) b4 b373 b33 (neg2 b36) b123 (neg2 b378) (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : ¬ v 275 := u17x0 (d13134 v h) (neg2 b8) b544 b4 b373 (neg2 b20) (neg2 b378) b280 b17 b7 (neg2 b93) b576 b444 (neg2 b137) b18 b276 (neg2 b69)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b325 : v 325 := u7x6 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b328 b324
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  have b543 : v 543 := u12x5 (d12993 v h) b443 b544 b4 b373 b6 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  exact u2x2 h.g31.c2710 (neg2 b543) (neg2 b83)

theorem d13136 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 612 ∨ ¬ v 59 ∨ ¬ v 29 ∨ v 508 ∨ v 475 ∨ ¬ v 378 ∨ v 476 ∨ v 507 ∨ v 509 ∨ v 17 ∨ ¬ v 93 ∨ v 207 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b293 : ¬ v 293 := u11x2 (d12765 v h) b576 b444 b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b477 : v 477 := u13x0 (d12698 v h) (neg2 b59) b612 b476 b475 b17 b509 (neg2 b29) b207 b20 (neg2 b93) (neg2 b102) b206
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13137 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 23 ∨ ¬ v 20 ∨ v 612 ∨ v 508 ∨ ¬ v 36 ∨ v 507 ∨ v 509 ∨ v 17 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  exact u4x4 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d13138 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 544 ∨ v 4 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 546 ∨ v 542 ∨ ¬ v 20 ∨ v 612 ∨ v 62 ∨ v 508 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 33 ∨ v 509 ∨ v 7 ∨ v 258 ∨ ¬ v 137 ∨ ¬ v 102 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b614 : ¬ v 614 := u17x0 (d12971 v h) b508 b33 (neg2 b36) b544 b4 (neg2 b6) (neg2 b5) b62 b8 (neg2 b20) b509 b7 b258 (neg2 b137) (neg2 b73) (neg2 b69)
  have b317 : ¬ v 317 := u11x0 (d12905 v h) b543 b546 b542 b410 b544 (neg2 b6) (neg2 b85) (neg2 b5) b1 (neg2 b84)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d13139 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 413 ∨ v 114 ∨ ¬ v 29 ∨ v 508 ∨ v 475 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b20 : v 20 := u17x0 (d13136 v h) b612 (neg2 b59) (neg2 b29) b508 b475 (neg2 b378) b476 b507 b509 b17 (neg2 b93) b207 b576 b444 (neg2 b102) b206
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b353 : ¬ v 353 := u5x1 (d10120 v h) b38 b509 b508 b507
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b35 : v 35 := u13x0 (d13137 v h) b23 (neg2 b20) b612 b508 (neg2 b36) b507 b509 b17 (neg2 b93) b576 b444 (neg2 b102)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b92 : v 92 := u12x3 (d12371 v h) b413 b114 b414 b17 b34 (neg2 b36) (neg2 b20) b113 b159 (neg2 b60) (neg2 b69)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b8 : v 8 := u21x0 (d13138 v h) b544 b4 (neg2 b6) (neg2 b5) b546 b542 (neg2 b20) b612 b62 b508 (neg2 b378) (neg2 b36) b33 b509 b7 b258 (neg2 b137) (neg2 b102) (neg2 b73) (neg2 b69)
  exact u4x4 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d13140 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 36 ∨ v 26 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u10x0 (d13135 v h) (neg2 b378) (neg2 b36) b26 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b373 : ¬ v 373 := u15x0 (d13139 v h) b413 b114 (neg2 b29) b508 b475 (neg2 b378) (neg2 b36) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  exact u3x3 h.g35.c3075 (neg2 b578) (neg2 b329) b18

theorem d13141 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 20 ∨ v 475 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 36 ∨ v 476 ∨ v 33 ∨ v 17 ∨ v 7 ∨ ¬ v 173 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b346 : ¬ v 346 := u3x0 h.g20.c1834 (neg2 b98) b7
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  exact u10x10 (d12969 v h) (neg2 b62) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)

theorem d13142 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 26 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u9x0 (d13140 v h) (neg2 b36) b26 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b20 : v 20 := u8x0 (d13077 v h) b475 (neg2 b62) b476 b7 b18 (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u14x0 (d13141 v h) (neg2 b20) b475 b58 (neg2 b62) (neg2 b36) b476 b33 b17 b7 (neg2 b173) b124 (neg2 b60) (neg2 b84)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  exact u10x10 (d12969 v h) (neg2 b62) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)

theorem d13143 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 26 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b36 : ¬ v 36 := u8x0 (d13142 v h) b26 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b62 : ¬ v 62 := u10x0 (d12969 v h) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b414 : ¬ v 414 := u5x2 (d12463 v h) b508 b507 b509 (neg2 b614)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b543 : ¬ v 543 := u2x0 h.g31.c2709 (neg2 b82)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b542 : ¬ v 542 := u5x0 (d12478 v h) (neg2 b37) (neg2 b40) (neg2 b347) (neg2 b365)
  have b22 : ¬ v 22 := u4x0 h.g4.c363 (neg2 b24) (neg2 b38) (neg2 b40)
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b544 : v 544 := u5x2 (d10135 v h) b305 b546 b543 (neg2 b85)
  have b4 : ¬ v 4 := u10x2 (d12988 v h) b414 (neg2 b64) b413 b411 (neg2 b378) b7 (neg2 b2) (neg2 b137) (neg2 b69)
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d13144 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 373 ∨ v 297 ∨ v 475 ∨ v 298 ∨ v 36 ∨ v 476 ∨ v 33 ∨ v 509 ∨ v 7 ∨ v 294 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u8x8 (d12839 v h) b7 b375 (neg2 b293) b373 b298 b297 b294 (neg2 b84)

theorem d13145 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 8 ∨ v 373 ∨ ¬ v 378 ∨ v 475 ∨ ¬ v 20 ∨ ¬ v 94 ∨ v 26 ∨ v 443 ∨ v 575 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b281 : ¬ v 281 := u9x0 (d12977 v h) b475 b26 b544 b4 (neg2 b378) b8 b476 (neg2 b85)
  have b6 : v 6 := u12x4 (d12993 v h) b443 b544 b4 b373 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b477 : v 477 := u5x2 (d10361 v h) b26 (neg2 b329) b476 b475
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b19 : v 19 := u8x1 (d11247 v h) (neg2 b329) b443 b575 (neg2 b93) b576 b444 b18
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b28 : v 28 := u6x0 (d10208 v h) (neg2 b293) b582 b579 (neg2 b94) b580
  exact u4x4 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27) (neg2 b28)

theorem d13147 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 373 ∨ ¬ v 378 ∨ ¬ v 27 ∨ v 475 ∨ ¬ v 20 ∨ ¬ v 94 ∨ v 36 ∨ v 580 ∨ v 476 ∨ v 26 ∨ v 33 ∨ v 509 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b341 : ¬ v 341 := u7x0 (d12512 v h) b393 b33 (neg2 b378) b509 b7 b36
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  exact u6x6 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94) b580

theorem d13148 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b36 : ¬ v 36 := u8x0 (d13142 v h) b26 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b62 : ¬ v 62 := u10x0 (d12969 v h) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b373 : ¬ v 373 := u8x0 (d13143 v h) b26 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : v 275 := u20x0 (d13147 v h) b373 (neg2 b378) (neg2 b27) b475 (neg2 b20) (neg2 b94) b36 b580 b476 b26 b33 b509 b17 b7 (neg2 b93) b576 b444 (neg2 b137) (neg2 b69)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b477 : ¬ v 477 := u6x3 (d10351 v h) b445 b443 b444 (neg2 b208) (neg2 b173)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d13149 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 476 ∨ ¬ v 26 ∨ v 33 ∨ v 509 ∨ v 17 ∨ v 7 ∨ ¬ v 173 ∨ ¬ v 2 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b584 : ¬ v 584 := u3x0 h.g36.c3140 (neg2 b59) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b365 : ¬ v 365 := u5x1 (d10123 v h) b40 b509 b508 b507
  have b598 : ¬ v 598 := u2x0 h.g37.c3288 b365
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b21 : v 21 := u13x2 (d12284 v h) b509 b7 b614 b33 (neg2 b378) b17 b612 b508 (neg2 b36) (neg2 b20) (neg2 b93) (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b95 : ¬ v 95 := u6x3 (d10222 v h) b40 (neg2 b317) b586 b584 b583
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b287 : ¬ v 287 := u8x4 (d10709 v h) (neg2 b114) b598 (neg2 b21) b5 (neg2 b373) (neg2 b9) b595
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u6x6 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)

theorem d13150 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 476 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b26 : v 26 := u7x0 (d13148 v h) b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b373 : ¬ v 373 := u16x0 (d13149 v h) (neg2 b378) (neg2 b36) (neg2 b208) b476 (neg2 b26) b33 b509 b17 b7 (neg2 b173) (neg2 b2) b444 (neg2 b102) (neg2 b60) b241
  have b1 : v 1 := u15x0 (d13133 v h) b373 b297 b123 b475 (neg2 b20) (neg2 b378) (neg2 b36) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b8 : v 8 := u13x6 (d13018 v h) b4 b373 b33 (neg2 b36) b123 (neg2 b378) (neg2 b20) b476 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : ¬ v 275 := u17x0 (d13134 v h) (neg2 b8) b544 b4 b373 (neg2 b20) (neg2 b378) b280 b17 b7 (neg2 b93) b576 b444 (neg2 b137) b18 b276 (neg2 b69)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b325 : v 325 := u7x6 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b328 b324
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b543 : v 543 := u6x4 (d10141 v h) b6 (neg2 b287) b546 b544 (neg2 b85)
  exact u2x2 h.g31.c2710 (neg2 b543) (neg2 b83)

theorem d13151 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 208 ∨ v 476 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u10x0 (d13150 v h) (neg2 b36) (neg2 b208) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  exact u14x14 (d13141 v h) (neg2 b208) (neg2 b20) b475 b58 (neg2 b62) (neg2 b36) b476 b33 b17 b7 (neg2 b173) b124 (neg2 b60) (neg2 b84)

theorem d13152 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 208 ∨ v 476 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : ¬ v 36 := u9x0 (d13151 v h) (neg2 b208) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b62 : ¬ v 62 := u10x0 (d12969 v h) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b414 : ¬ v 414 := u5x2 (d12463 v h) b508 b507 b509 (neg2 b614)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b543 : ¬ v 543 := u2x0 h.g31.c2709 (neg2 b82)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b542 : ¬ v 542 := u5x0 (d12478 v h) (neg2 b37) (neg2 b40) (neg2 b347) (neg2 b365)
  have b22 : ¬ v 22 := u4x0 h.g4.c363 (neg2 b24) (neg2 b38) (neg2 b40)
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b544 : v 544 := u5x2 (d10135 v h) b305 b546 b543 (neg2 b85)
  have b4 : ¬ v 4 := u10x2 (d12988 v h) b414 (neg2 b64) b413 b411 (neg2 b378) b7 (neg2 b2) (neg2 b137) (neg2 b69)
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d13153 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 8 ∨ v 544 ∨ v 4 ∨ v 373 ∨ ¬ v 378 ∨ v 298 ∨ v 297 ∨ v 475 ∨ v 476 ∨ v 7 ∨ ¬ v 137 ∨ v 294 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b293 : ¬ v 293 := u8x2 (d12839 v h) b7 b375 b373 b298 b297 b294 (neg2 b84)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : ¬ v 341 := u7x2 (d12894 v h) b8 (neg2 b281) (neg2 b378) b544 b4 (neg2 b85)
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13154 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 544 ∨ v 4 ∨ v 373 ∨ ¬ v 378 ∨ v 298 ∨ v 297 ∨ v 475 ∨ v 476 ∨ v 7 ∨ ¬ v 137 ∨ v 294 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b414 : v 414 := u14x0 (d13153 v h) b8 b544 b4 b373 (neg2 b378) b298 b297 b475 b476 b7 (neg2 b137) b294 (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13155 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 377 ∨ v 59 ∨ v 373 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 20 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  exact u4x4 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b51) (neg2 b52)

theorem d13156 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 476 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : v 26 := u7x0 (d13148 v h) b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b36 : ¬ v 36 := u9x0 (d13151 v h) (neg2 b208) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b62 : ¬ v 62 := u10x0 (d12969 v h) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b373 : ¬ v 373 := u9x0 (d13152 v h) (neg2 b208) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : v 508 := u12x0 (d13144 v h) b373 b297 b475 b298 b36 b476 b33 b509 b7 b294 (neg2 b84)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b275 : v 275 := u12x0 (d13155 v h) (neg2 b377) b59 b373 (neg2 b378) b5 (neg2 b20) b17 b7 (neg2 b93) b576 b444
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b477 : ¬ v 477 := u6x3 (d10351 v h) b445 b443 b444 (neg2 b208) (neg2 b173)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d13157 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 378 ∨ v 476 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u8x0 (d13156 v h) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b413 : v 413 := u15x1 (d13139 v h) (neg2 b373) b114 (neg2 b29) b508 b475 (neg2 b378) (neg2 b36) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b20 : v 20 := u17x0 (d13136 v h) b612 (neg2 b59) (neg2 b29) b508 b475 (neg2 b378) b476 b507 b509 b17 (neg2 b93) b207 b576 b444 (neg2 b102) b206
  have b286 : v 286 := u6x2 (d12178 v h) (neg2 b281) b285 (neg2 b137) (neg2 b60) (neg2 b69)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b103 : v 103 := u2x1 h.g15.c1371 (neg2 b286)
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b44 : v 44 := u5x0 (d10314 v h) (neg2 b103) b208 b207 b206
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d13158 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 347 ∨ ¬ v 29 ∨ v 475 ∨ v 476 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  exact u5x5 (d10366 v h) (neg2 b335) b27 b477 b476 b475

theorem d13159 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 476 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u8x0 (d13156 v h) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b374 : ¬ v 374 := u10x0 (d13158 v h) (neg2 b347) (neg2 b29) b475 b476 b17 b7 (neg2 b93) b576 b444
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b373 : ¬ v 373 := u9x0 (d13157 v h) (neg2 b378) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d13160 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : ¬ v 208 := u8x0 (d13156 v h) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u10x0 (d13158 v h) (neg2 b347) (neg2 b29) b475 b476 b17 b7 (neg2 b93) b576 b444
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b378 : ¬ v 378 := u8x0 (d13159 v h) b476 b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b20 : v 20 := u8x0 (d13077 v h) b475 (neg2 b62) b476 b7 b18 (neg2 b60) (neg2 b69)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  exact u10x10 (d12969 v h) (neg2 b62) b475 b346 b298 b297 b345 b476 b7 (neg2 b60) (neg2 b84)

theorem d13161 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ ¬ v 378 ∨ v 9 ∨ v 540 ∨ v 373 ∨ v 280 ∨ v 33 ∨ v 509 ∨ v 279 ∨ v 17 ∨ v 7 ∨ v 444 ∨ ¬ v 137 ∨ v 18 ∨ v 276 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b277 : v 277 := u8x7 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276
  have b1 : v 1 := u5x2 (d8416 v h) (neg2 b275) b542 b540 (neg2 b84)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b82 : v 82 := u2x1 h.g15.c1304 (neg2 b277)
  have b413 : ¬ v 413 := u3x0 h.g24.c2187 (neg2 b305) b12
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u6x6 (d12721 v h) b414 b373 (neg2 b82) b413 (neg2 b137) (neg2 b69)

theorem d13162 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 378 ∨ v 373 ∨ v 328 ∨ v 280 ∨ v 17 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b277 : ¬ v 277 := u3x0 h.g15.c1308 (neg2 b79) b17
  have b325 : ¬ v 325 := u3x0 h.g19.c1680 (neg2 b79) b17
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d13163 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u7x0 (d13148 v h) b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b476 : v 476 := u7x0 (d13160 v h) b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b508 : v 508 := u16x0 (d13161 v h) (neg2 b378) b9 b540 b373 b280 b33 b509 b279 b17 b7 b444 (neg2 b137) b18 b276 (neg2 b69)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b79 : ¬ v 79 := u10x0 (d13162 v h) (neg2 b378) b373 b328 b280 b17 b7 b18 (neg2 b60) (neg2 b69)
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b4 : v 4 := u7x0 (d10071 v h) (neg2 b85) b334 b331 (neg2 b329) b333 b330
  have b90 : v 90 := u6x0 (d10070 v h) b334 b331 (neg2 b329) b333 b330
  exact u4x4 (d9413 v h) (neg2 b90) (neg2 b4) (neg2 b69) (neg2 b137)

theorem d13164 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 347 ∨ v 375 ∨ v 374 ∨ v 349 ∨ ¬ v 29 ∨ v 243 ∨ v 373 ∨ ¬ v 476 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b53 : ¬ v 53 := u4x3 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b50)
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b351 : v 351 := u7x5 (d10092 v h) b9 (neg2 b84) b352 (neg2 b347) b349 b348
  have b97 : v 97 := u2x1 h.g21.c1871 (neg2 b351)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b5 : ¬ v 5 := u4x1 h.g1.c148 (neg2 b2) (neg2 b50) (neg2 b51)
  have b27 : ¬ v 27 := u4x1 h.g5.c484 (neg2 b26) (neg2 b50) (neg2 b51)
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  exact u2x2 h.g26.c2275 b377 b61

theorem d13165 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 518 ∨ ¬ v 347 ∨ v 379 ∨ ¬ v 22 ∨ v 9 ∨ v 540 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b517 : v 517 := u5x3 (d9979 v h) (neg2 b60) b379 b34 b518
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b539 : v 539 := u6x4 (d11689 v h) b9 (neg2 b347) (neg2 b299) b540 (neg2 b84)
  exact u5x5 (d11215 v h) (neg2 b3) b9 (neg2 b22) b413 (neg2 b539)

theorem d13166 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 375 ∨ v 374 ∨ ¬ v 22 ∨ v 349 ∨ v 79 ∨ v 58 ∨ ¬ v 29 ∨ v 243 ∨ ¬ v 36 ∨ v 540 ∨ v 373 ∨ ¬ v 476 ∨ ¬ v 26 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b50 : ¬ v 50 := u13x0 (d13164 v h) (neg2 b347) b375 b374 b349 (neg2 b29) b243 b373 (neg2 b476) (neg2 b26) b18 (neg2 b60) (neg2 b69)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b34 : v 34 := u10x0 (d13165 v h) b518 (neg2 b347) b379 (neg2 b22) b9 b540 (neg2 b102) (neg2 b60) (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b351 : v 351 := u7x5 (d10092 v h) b9 (neg2 b84) b352 (neg2 b347) b349 b348
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b91 : ¬ v 91 := u3x1 h.g21.c1872 (neg2 b351) b9
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d13167 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b26 : v 26 := u7x0 (d13148 v h) b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b476 : v 476 := u7x0 (d13160 v h) b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b378 : ¬ v 378 := u7x0 (d13163 v h) b33 b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b347 : ¬ v 347 := u18x0 (d13166 v h) b375 b374 (neg2 b22) b349 b79 b58 (neg2 b29) b243 (neg2 b36) b540 b373 (neg2 b476) (neg2 b26) b33 (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b100 : v 100 := u10x1 (d13112 v h) (neg2 b34) b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d13168 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 30 ∨ v 78 ∨ ¬ v 29 ∨ v 243 ∨ v 600 ∨ v 596 ∨ v 540 ∨ v 507 ∨ v 599 ∨ ¬ v 36 ∨ v 508 ∨ ¬ v 208 ∨ v 58 ∨ v 595 ∨ v 539 ∨ v 509 ∨ v 17 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b365 : ¬ v 365 := u5x1 (d10123 v h) b40 b509 b508 b507
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b287 : ¬ v 287 := u9x0 (d12005 v h) b596 b540 b539 b595 b11 b5 (neg2 b98) (neg2 b84)
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b305 : ¬ v 305 := u6x1 (d10248 v h) b12 b602 b600 (neg2 b99) b599
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b542 : v 542 := u5x1 (d10127 v h) b305 b540 b539 (neg2 b84)
  exact u3x3 h.g31.c2697 (neg2 b542) (neg2 b335) b5

theorem d13169 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 78 ∨ ¬ v 29 ∨ v 243 ∨ v 600 ∨ v 596 ∨ v 540 ∨ v 507 ∨ v 599 ∨ ¬ v 36 ∨ v 508 ∨ ¬ v 208 ∨ v 58 ∨ v 595 ∨ v 539 ∨ v 509 ∨ v 17 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b22 : v 22 := u21x0 (d13168 v h) (neg2 b30) b78 (neg2 b29) b243 b600 b596 b540 b507 b599 (neg2 b36) b508 (neg2 b208) b58 b595 b539 b509 b17 b18 (neg2 b60) (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g3.c324 (neg2 b22) (neg2 b27) (neg2 b30)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : ¬ v 287 := u6x1 (d10203 v h) b19 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d13170 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 29 ∨ v 243 ∨ v 413 ∨ v 600 ∨ v 596 ∨ v 540 ∨ v 507 ∨ v 599 ∨ ¬ v 36 ∨ v 508 ∨ v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 595 ∨ v 539 ∨ ¬ v 33 ∨ v 509 ∨ v 17 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b30 : ¬ v 30 := u20x0 (d13169 v h) b78 (neg2 b29) b243 b600 b596 b540 b507 b599 (neg2 b36) b508 (neg2 b208) b58 b595 b539 b509 b17 b18 (neg2 b60) (neg2 b69)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b154 : v 154 := u6x2 (d9817 v h) b78 (neg2 b74) b153 b152 b26
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b16 : ¬ v 16 := u4x1 h.g2.c221 (neg2 b10) (neg2 b29) (neg2 b32)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b24 : v 24 := u12x0 (d12291 v h) b576 b444 b509 (neg2 b317) b507 b443 b575 b508 (neg2 b36) (neg2 b20) (neg2 b93)
  have b19 : ¬ v 19 := u4x0 h.g3.c326 (neg2 b24) (neg2 b27) (neg2 b32)
  have b21 : ¬ v 21 := u4x0 h.g4.c333 (neg2 b24) (neg2 b29) (neg2 b32)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : ¬ v 287 := u6x1 (d10203 v h) b19 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d13171 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 243 ∨ v 413 ∨ v 596 ∨ v 540 ∨ v 4 ∨ v 507 ∨ v 543 ∨ v 599 ∨ ¬ v 36 ∨ v 508 ∨ v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 595 ∨ v 539 ∨ ¬ v 33 ∨ v 509 ∨ v 17 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b600 : ¬ v 600 := u3x0 h.g37.c3315 (neg2 b60) b4
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b414 : v 414 := u22x0 (d13170 v h) (neg2 b29) b243 b413 b600 b596 b540 b507 b599 (neg2 b36) b508 b26 (neg2 b208) (neg2 b373) b595 b539 (neg2 b33) b509 b17 (neg2 b102) (neg2 b60) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b6 : v 6 := u9x2 (d8351 v h) (neg2 b329) b544 b444 b443 b4 b543 (neg2 b85) b18
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d13172 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 544 ∨ v 596 ∨ ¬ v 34 ∨ v 507 ∨ v 543 ∨ v 8 ∨ ¬ v 36 ∨ v 508 ∨ ¬ v 20 ∨ v 58 ∨ v 595 ∨ v 509 ∨ v 17 ∨ v 7 ∨ v 113 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b598 : ¬ v 598 := u3x0 h.g37.c3294 (neg2 b353) b11
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : ¬ v 98 := u6x2 (d10242 v h) b7 (neg2 b293) b595 b596 b598
  exact u2x2 h.g7.c667 (neg2 b114) b98

theorem d13173 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 507 ∨ ¬ v 36 ∨ v 508 ∨ v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b599 : ¬ v 599 := u3x0 h.g37.c3308 (neg2 b378) b8
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b596 : ¬ v 596 := u3x0 h.g37.c3273 (neg2 b59) b1
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b413 : ¬ v 413 := u13x0 (d13010 v h) b4 b508 b507 (neg2 b36) (neg2 b378) b8 (neg2 b20) b509 b476 b18 (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u19x0 (d13172 v h) b544 b596 (neg2 b34) b507 b543 b8 (neg2 b36) b508 (neg2 b20) b58 b595 b509 b17 b7 b113 (neg2 b85) (neg2 b2) (neg2 b73)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b243 : v 243 := u22x1 (d13171 v h) (neg2 b29) b413 b596 b540 b4 b507 b543 b599 (neg2 b36) b508 b26 (neg2 b208) (neg2 b373) b595 b539 (neg2 b33) b509 b17 (neg2 b102) (neg2 b60) (neg2 b69)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b287 : ¬ v 287 := u6x1 (d10129 v h) b5 b542 b540 b539 (neg2 b84)
  have b30 : v 30 := u6x0 (d10211 v h) (neg2 b305) b582 b579 (neg2 b94) b580
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u9x9 (d11996 v h) (neg2 b335) b1 b22 b5 b576 b575 b19 (neg2 b84) (neg2 b59)

theorem d13174 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 29 ∨ v 147 ∨ v 12 ∨ ¬ v 98 ∨ v 413 ∨ v 414 ∨ v 507 ∨ v 543 ∨ v 599 ∨ ¬ v 36 ∨ v 508 ∨ v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 595 ∨ v 539 ∨ ¬ v 33 ∨ v 509 ∨ v 17 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b64 : ¬ v 64 := u5x0 (d10419 v h) b12 b414 b413 b411
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b10 : v 10 := u7x4 (d8264 v h) b18 b414 b243 b147 b413 b12
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b596 : v 596 := u22x3 (d13171 v h) (neg2 b29) b243 b413 b540 b4 b507 b543 b599 (neg2 b36) b508 b26 (neg2 b208) (neg2 b373) b595 b539 (neg2 b33) b509 b17 (neg2 b102) (neg2 b60) (neg2 b69)
  exact u3x3 h.g37.c3273 (neg2 b596) (neg2 b59) b1

theorem d13175 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 12 ∨ ¬ v 38 ∨ ¬ v 24 ∨ ¬ v 98 ∨ v 413 ∨ v 414 ∨ v 507 ∨ v 543 ∨ v 599 ∨ ¬ v 36 ∨ v 508 ∨ v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 595 ∨ v 539 ∨ ¬ v 33 ∨ v 509 ∨ v 17 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b243 : v 243 := u23x0 (d13174 v h) (neg2 b29) b147 b12 (neg2 b98) b413 b414 b507 b543 b599 (neg2 b36) b508 b26 (neg2 b208) (neg2 b373) b595 b539 (neg2 b33) b509 b17 (neg2 b102) (neg2 b60) (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b30 : ¬ v 30 := u5x1 (d9406 v h) (neg2 b173) (neg2 b38) (neg2 b95) (neg2 b94)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b154 : ¬ v 154 := u2x0 h.g9.c821 b32
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d13176 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ ¬ v 36 ∨ v 508 ∨ v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b599 : ¬ v 599 := u3x0 h.g37.c3308 (neg2 b378) b8
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : ¬ v 34 := u14x0 (d13173 v h) b507 (neg2 b36) b508 b26 (neg2 b208) (neg2 b373) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b114 : v 114 := u12x1 (d12371 v h) b413 b414 b92 b17 b34 (neg2 b36) (neg2 b20) b113 b159 (neg2 b60) (neg2 b69)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b12 : ¬ v 12 := u4x2 (d10551 v h) (neg2 b33) (neg2 b157) (neg2 b59)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b365 : ¬ v 365 := u5x1 (d10123 v h) b40 b509 b508 b507
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b29 : ¬ v 29 := u23x0 (d13175 v h) b12 (neg2 b38) (neg2 b24) (neg2 b98) b413 b414 b507 b543 b599 (neg2 b36) b508 b26 (neg2 b208) (neg2 b373) b595 b539 (neg2 b33) b509 b17 (neg2 b102) (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b10 : v 10 := u7x4 (d8264 v h) b18 b414 b243 b147 b413 b12
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b600 : v 600 := u6x3 (d10249 v h) b8 (neg2 b293) b602 (neg2 b99) b599
  exact u3x3 h.g37.c3315 (neg2 b600) (neg2 b60) b4

theorem d13177 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 507 ∨ v 297 ∨ v 475 ∨ v 345 ∨ v 476 ∨ v 7 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b346 : ¬ v 346 := u3x0 h.g20.c1834 (neg2 b98) b7
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13181 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 544 ∨ v 612 ∨ v 38 ∨ v 355 ∨ v 543 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 443 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 444 ∨ ¬ v 102 ∨ v 354 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b97 : v 97 := u5x0 (d10098 v h) b354 b355 (neg2 b353) b358
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  exact u4x4 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d13182 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 508 ∨ v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b354 : ¬ v 354 := u2x0 h.g21.c1888 (neg2 b60)
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b507 : v 507 := u13x0 (d13176 v h) (neg2 b36) b508 b26 (neg2 b208) (neg2 b373) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b98 : ¬ v 98 := u9x0 (d13177 v h) (neg2 b507) b297 b475 b345 b476 b7 (neg2 b60) (neg2 b84)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b380 : ¬ v 380 := u3x1 h.g29.c2548 (neg2 b507) b38
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b477 : ¬ v 477 := u15x0 (d13181 v h) b544 b612 b38 b355 b543 b8 (neg2 b36) (neg2 b208) b443 (neg2 b173) (neg2 b85) b444 (neg2 b102) b354
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b614 : v 614 := u5x2 (d10272 v h) b38 (neg2 b305) b612 (neg2 b102)
  have b30 : v 30 := u6x0 (d10043 v h) (neg2 b94) b310 (neg2 b305) b307 b306
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b24 : ¬ v 24 := u4x1 h.g4.c335 (neg2 b22) (neg2 b30) (neg2 b32)
  exact u3x3 h.g22.c2011 (neg2 b369) (neg2 b93) b24

theorem d13183 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 482 ∨ v 507 ∨ v 508 ∨ ¬ v 27 ∨ ¬ v 59 ∨ ¬ v 33 ∨ v 509 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b25 : v 25 := u4x1 (d9757 v h) (neg2 b59) b481 b482
  have b335 : v 335 := u2x1 h.g26.c2331 (neg2 b450)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  exact u5x5 (d10121 v h) b35 (neg2 b335) b509 b508 b507

theorem d13184 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : ¬ v 36 := u12x0 (d13182 v h) b508 b26 (neg2 b208) (neg2 b373) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b376 : v 376 := u2x0 h.g24.c2155 (neg2 b82)
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b41 : v 41 := u9x0 (d13183 v h) b482 b507 b508 (neg2 b27) (neg2 b59) (neg2 b33) b509 b17
  have b34 : ¬ v 34 := u4x1 h.g6.c505 (neg2 b33) (neg2 b41) (neg2 b42)
  have b1 : ¬ v 1 := u4x0 h.g1.c113 (neg2 b2) (neg2 b41) (neg2 b42)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  exact u5x5 (d12478 v h) (neg2 b542) (neg2 b37) (neg2 b40) (neg2 b347) (neg2 b365)

theorem d13187 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 305 ∨ v 477 ∨ ¬ v 27 ∨ v 475 ∨ v 476 ∨ v 17 ∨ ¬ v 93 ∨ v 576 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b578 : v 578 := u6x3 (d10202 v h) b22 (neg2 b305) b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d13189 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 380 ∨ ¬ v 22 ∨ ¬ v 305 ∨ ¬ v 341 ∨ v 580 ∨ ¬ v 20 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b30 : ¬ v 30 := u4x2 h.g4.c335 (neg2 b22) (neg2 b24) (neg2 b32)
  have b28 : ¬ v 28 := u4x2 h.g4.c330 (neg2 b20) (neg2 b24) (neg2 b32)
  have b579 : ¬ v 579 := u3x0 h.g35.c3095 (neg2 b380) b30
  have b582 : v 582 := u6x2 (d10211 v h) b30 (neg2 b305) b579 (neg2 b94) b580
  exact u3x3 h.g35.c3118 (neg2 b582) (neg2 b341) b28

theorem d13190 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 36 ∨ v 612 ∨ v 540 ∨ ¬ v 508 ∨ v 580 ∨ ¬ v 27 ∨ v 475 ∨ ¬ v 20 ∨ ¬ v 94 ∨ v 476 ∨ v 539 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b22 : v 22 := u10x0 (d13187 v h) (neg2 b305) b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b614 : v 614 := u5x2 (d10272 v h) b38 (neg2 b305) b612 (neg2 b102)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  have b24 : ¬ v 24 := u9x0 (d13189 v h) (neg2 b32) (neg2 b380) (neg2 b22) (neg2 b305) (neg2 b341) b580 (neg2 b20) (neg2 b94)
  have b445 : v 445 := u5x2 (d10349 v h) b24 (neg2 b365) b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  exact u7x7 (d11388 v h) (neg2 b311) (neg2 b445) b539 b540 b542 (neg2 b84) (neg2 b19)

theorem d13191 (v : Nat → Prop) (h : Inputs v) : v 578 ∨ ¬ v 445 ∨ ¬ v 477 ∨ ¬ v 27 ∨ v 575 ∨ ¬ v 93 ∨ v 576 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : ¬ v 578 := fun z => rejected (Or.inl z)
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d13192 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 612 ∨ v 544 ∨ v 540 ∨ v 4 ∨ ¬ v 9 ∨ ¬ v 508 ∨ v 580 ∨ v 26 ∨ ¬ v 208 ∨ v 411 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 17 ∨ v 7 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b281 : ¬ v 281 := u9x0 (d12977 v h) b475 b26 b544 b4 (neg2 b378) b8 b476 (neg2 b85)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b477 : v 477 := u19x0 (d13190 v h) (neg2 b36) b612 b540 (neg2 b508) b580 (neg2 b27) b475 (neg2 b20) (neg2 b94) b476 b539 b17 b7 (neg2 b93) b576 b444 (neg2 b102) (neg2 b84)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  have b14 : v 14 := u3x2 h.g31.c2741 (neg2 b546) (neg2 b359)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d13193 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 36 ∨ v 612 ∨ ¬ v 34 ∨ v 26 ∨ v 133 ∨ v 345 ∨ ¬ v 373 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b596 : ¬ v 596 := u3x0 h.g37.c3273 (neg2 b59) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b293 : ¬ v 293 := u6x1 (d10128 v h) b7 b542 b540 b539 (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b38 : v 38 := u5x0 (d10272 v h) (neg2 b305) b614 b612 (neg2 b102)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b376 : v 376 := u2x0 h.g24.c2156 (neg2 b83)
  have b98 : ¬ v 98 := u6x2 (d10240 v h) b11 (neg2 b305) b595 b596 b598
  have b486 : v 486 := u5x4 (d9952 v h) b62 (neg2 b376) b485 b26
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b49 : ¬ v 49 := u4x2 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b50)
  have b54 : ¬ v 54 := u4x3 h.g6.c543 (neg2 b34) (neg2 b38) (neg2 b50)
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  exact u2x2 h.g8.c719 (neg2 b132) b54

theorem d13194 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b508 : v 508 := u11x0 (d13184 v h) b26 (neg2 b208) (neg2 b373) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b36 : ¬ v 36 := u23x0 (d13192 v h) b612 b544 b540 b4 (neg2 b9) (neg2 b508) b580 b26 (neg2 b208) b411 b476 (neg2 b378) (neg2 b33) b17 b7 (neg2 b173) (neg2 b3) (neg2 b85) b576 b444 (neg2 b102) (neg2 b84)
  have b341 : ¬ v 341 := u15x0 (d13193 v h) b36 b612 (neg2 b34) b26 b133 b345 (neg2 b373) (neg2 b378) (neg2 b33) b7 (neg2 b2) (neg2 b102) (neg2 b60) (neg2 b84)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d13195 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 540 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 475 ∨ ¬ v 20 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 509 ∨ v 17 ∨ v 7 ∨ v 113 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b596 : ¬ v 596 := u3x0 h.g37.c3273 (neg2 b59) b1
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b293 : ¬ v 293 := u19x0 (d13172 v h) b544 b596 (neg2 b34) b507 b543 b8 (neg2 b36) b508 (neg2 b20) b58 b595 b509 b17 b7 b113 (neg2 b85) (neg2 b2) (neg2 b73)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : v 542 := u6x2 (d10129 v h) b5 (neg2 b287) b540 b539 (neg2 b84)
  exact u3x3 h.g31.c2698 (neg2 b542) (neg2 b341) b7

theorem d13196 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 413 ∨ v 34 ∨ v 540 ∨ v 158 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 475 ∨ ¬ v 20 ∨ v 476 ∨ v 539 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ v 159 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b22 : v 22 := u10x0 (d13187 v h) (neg2 b305) b477 (neg2 b27) b475 b476 b17 (neg2 b93) b576 b444
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d13197 (v : Nat → Prop) (h : Inputs v) : v 540 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : ¬ v 540 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b26 : v 26 := u10x0 (d13194 v h) (neg2 b208) (neg2 b373) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b34 : ¬ v 34 := u22x0 (d13195 v h) b540 b508 (neg2 b36) (neg2 b26) (neg2 b27) b475 (neg2 b20) (neg2 b373) b476 (neg2 b378) (neg2 b33) b509 b17 b7 b113 (neg2 b3) (neg2 b85) (neg2 b2) b444 (neg2 b60) (neg2 b84)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : ¬ v 281 := u6x0 (d12178 v h) b285 b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b477 : v 477 := u20x0 (d13196 v h) b413 b34 b540 b158 b8 (neg2 b36) (neg2 b27) b475 (neg2 b20) b476 b539 b17 b7 (neg2 b93) b576 b444 b159 (neg2 b75) (neg2 b84)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d13198 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ v 543 ∨ ¬ v 36 ∨ ¬ v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 33 ∨ v 443 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b354 : ¬ v 354 := u2x0 h.g21.c1888 (neg2 b60)
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b307 : ¬ v 307 := u2x0 h.g17.c1530 (neg2 b64)
  have b355 : ¬ v 355 := u2x0 h.g21.c1902 (neg2 b64)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b477 : ¬ v 477 := u15x0 (d13181 v h) b544 b612 b38 b355 b543 b8 (neg2 b36) (neg2 b208) b443 (neg2 b173) (neg2 b85) b444 (neg2 b102) b354
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  have b353 : ¬ v 353 := u5x1 (d10365 v h) b30 b477 b476 b475
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d13199 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : v 26 := u10x0 (d13194 v h) (neg2 b208) (neg2 b373) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b540 : ¬ v 540 := u16x0 (d13198 v h) b543 (neg2 b36) (neg2 b26) (neg2 b208) (neg2 b373) b476 (neg2 b33) b443 (neg2 b173) (neg2 b3) (neg2 b85) (neg2 b2) b444 (neg2 b102) (neg2 b60)
  have b508 : v 508 := u12x1 (d13197 v h) b540 (neg2 b36) (neg2 b208) (neg2 b373) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b477 : v 477 := u19x0 (d13190 v h) (neg2 b36) b612 b540 (neg2 b508) b580 (neg2 b27) b475 (neg2 b20) (neg2 b94) b476 b539 b17 b7 (neg2 b93) b576 b444 (neg2 b102) (neg2 b84)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b13 : v 13 := u10x5 (d6137 v h) (neg2 b293) (neg2 b84) b540 b28 b579 (neg2 b94) b539 b580 b7
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  exact u3x3 h.g39.c3459 (neg2 b614) (neg2 b359) b39

theorem d13200 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 507 ∨ v 36 ∨ v 61 ∨ ¬ v 26 ∨ ¬ v 208 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 33 ∨ v 509 ∨ v 17 ∨ v 7 ∨ ¬ v 173 ∨ v 576 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b502 : ¬ v 502 := u2x0 h.g29.c2512 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b41 : v 41 := u9x0 (d13183 v h) b482 b507 b508 (neg2 b27) (neg2 b59) (neg2 b33) b509 b17
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b470 : ¬ v 470 := u2x0 h.g27.c2387 (neg2 b359)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b469 : ¬ v 469 := u2x0 h.g27.c2385 b47
  have b501 : ¬ v 501 := u2x0 h.g28.c2511 b47
  have b23 : v 23 := u5x2 (d9944 v h) b61 (neg2 b381) b470 b469
  have b31 : v 31 := u5x3 (d9968 v h) b62 (neg2 b381) b502 b501
  have b37 : ¬ v 37 := u4x2 h.g4.c360 (neg2 b21) (neg2 b23) (neg2 b39)
  have b34 : ¬ v 34 := u4x2 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b39)
  have b35 : ¬ v 35 := u4x2 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b39)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  exact u5x5 (d10273 v h) b35 (neg2 b287) b614 b612 (neg2 b102)

theorem d13201 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 540 ∨ v 25 ∨ ¬ v 34 ∨ v 346 ∨ v 5 ∨ v 345 ∨ v 62 ∨ v 539 ∨ ¬ v 33 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b293 : ¬ v 293 := u6x1 (d10128 v h) b7 b542 b540 b539 (neg2 b84)
  have b287 : ¬ v 287 := u6x1 (d10129 v h) b5 b542 b540 b539 (neg2 b84)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b376 : v 376 := u2x0 h.g24.c2156 (neg2 b83)
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b454 : v 454 := u5x4 (d9929 v h) (neg2 b60) (neg2 b376) b453 b18
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  exact u4x4 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d13202 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 373 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 7 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b33 : v 33 := u6x0 (d13167 v h) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u5x0 (d13129 v h) b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : ¬ v 18 := u4x0 (d12968 v h) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b26 : v 26 := u10x0 (d13194 v h) (neg2 b208) (neg2 b373) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b36 : ¬ v 36 := u10x0 (d13199 v h) (neg2 b208) (neg2 b373) b476 (neg2 b378) b509 b7 (neg2 b102) (neg2 b60) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b508 : v 508 := u18x0 (d13200 v h) b507 b36 b61 (neg2 b26) (neg2 b208) (neg2 b373) b476 (neg2 b33) b509 b17 b7 (neg2 b173) b576 b444 (neg2 b102) (neg2 b60) (neg2 b84)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b341 : ¬ v 341 := u14x0 (d13201 v h) b540 b25 (neg2 b34) b346 b5 b345 b62 b539 (neg2 b33) b7 b18 (neg2 b60) (neg2 b84)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b481 : v 481 := u4x2 (d9757 v h) (neg2 b59) b25 b482
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b542 : v 542 := u9x5 (d9253 v h) b7 (neg2 b293) b540 b539 b118 (neg2 b59) b25 b58
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b335 : ¬ v 335 := u3x1 h.g31.c2697 (neg2 b542) b5
  have b453 : ¬ v 453 := u2x0 h.g26.c2341 b42
  have b376 : v 376 := u2x0 h.g24.c2155 (neg2 b82)
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  exact u5x5 (d9929 v h) (neg2 b60) (neg2 b376) b453 b18 b454

theorem d13203 (v : Nat → Prop) (h : Inputs v) : v 335 ∨ ¬ v 305 ∨ v 546 ∨ ¬ v 34 ∨ v 543 ∨ v 208 ∨ ¬ v 59 ∨ ¬ v 33 ∨ v 17 ∨ v 207 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 60 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : ¬ v 335 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b6 : v 6 := u6x0 (d10141 v h) (neg2 b287) b546 b544 b543 (neg2 b85)
  have b44 : ¬ v 44 := u4x3 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b103 : ¬ v 103 := u5x1 (d10314 v h) b44 b208 b207 b206
  have b453 : ¬ v 453 := u2x0 h.g26.c2341 b42
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b376 : ¬ v 376 := u5x1 (d9929 v h) (neg2 b60) b453 b18 b454
  have b307 : v 307 := u5x3 (d10042 v h) b96 b310 (neg2 b305) b306
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  exact u2x2 h.g17.c1529 (neg2 b307) b82

theorem d13204 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 608 ∨ ¬ v 34 ∨ ¬ v 22 ∨ v 543 ∨ v 208 ∨ ¬ v 59 ∨ v 476 ∨ v 539 ∨ ¬ v 33 ∨ v 509 ∨ v 17 ∨ v 7 ∨ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b335 : v 335 := u16x0 (d13203 v h) (neg2 b305) b546 (neg2 b34) b543 b208 (neg2 b59) (neg2 b33) b17 b207 (neg2 b173) (neg2 b3) (neg2 b85) b18 (neg2 b60) b206
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b287 : ¬ v 287 := u6x1 (d10129 v h) b5 b542 b540 b539 (neg2 b84)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b30 : v 30 := u6x0 (d10267 v h) (neg2 b305) b610 b608 (neg2 b101) b607
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d13205 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 544 ∨ v 596 ∨ ¬ v 34 ∨ v 8 ∨ v 508 ∨ v 475 ∨ v 507 ∨ ¬ v 36 ∨ v 58 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 17 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b20 : v 20 := u11x9 (d12765 v h) b576 b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 (neg2 b93)
  exact u19x19 (d13172 v h) (neg2 b293) b544 b596 (neg2 b34) b507 b543 b8 (neg2 b36) b508 (neg2 b20) b58 b595 b509 b17 b7 b113 (neg2 b85) (neg2 b2) (neg2 b73)

end Cached8101.AsymSevenEight
