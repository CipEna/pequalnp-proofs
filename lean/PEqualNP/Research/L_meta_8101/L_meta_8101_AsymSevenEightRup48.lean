import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup47

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d20741 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 34 ∨ ¬ v 102 ∨ ¬ v 86 ∨ ¬ v 58 ∨ ¬ v 378 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 60 ∨ v 548 ∨ v 444 ∨ v 612 ∨ v 81 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b17 : v 17 := u8x3 (d18397 v h) b548 b7 (neg2 b86) b19 (neg2 b58) (neg2 b378) b444
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  exact u5x5 (d10278 v h) (neg2 b281) b34 b614 b612 (neg2 b102)

theorem d20742 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 95 ∨ v 355 ∨ v 307 ∨ ¬ v 102 ∨ ¬ v 86 ∨ v 547 ∨ v 548 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b353 : ¬ v 353 := u5x0 (d18889 v h) b358 b355 (neg2 b95) b38
  have b305 : ¬ v 305 := u5x0 (d18924 v h) b310 b38 b307 (neg2 b95)
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d20743 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 24 ∨ ¬ v 100 ∨ ¬ v 86 ∨ v 603 ∨ v 547 ∨ v 604 ∨ v 548 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b353 : ¬ v 353 := u8x0 (d18128 v h) (neg2 b100) b24 b22 b604 b444 b603 b443
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b606 : v 606 := u6x5 (d10259 v h) b22 (neg2 b305) (neg2 b100) b604 b603
  have b365 : ¬ v 365 := u5x1 (d10349 v h) b24 b445 b443 b444
  exact u2x2 h.g38.c3370 (neg2 b606) b365

theorem d20744 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 102 ∨ ¬ v 3 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b2 : v 2 := u7x0 (d20735 v h) (neg2 b3) b60 (neg2 b508) (neg2 b18) b21 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b69 : ¬ v 69 := u8x0 (d20738 v h) (neg2 b2) b60 b576 b444 (neg2 b508) (neg2 b18) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b101 : ¬ v 101 := u9x0 (d20739 v h) (neg2 b379) (neg2 b377) b26 b60 b444 (neg2 b29) b608 (neg2 b9)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b136 : v 136 := u6x2 (d17854 v h) (neg2 b208) b26 b6 b444 (neg2 b68)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b604 : ¬ v 604 := u3x0 h.g38.c3359 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b34 : ¬ v 34 := u6x0 (d20740 v h) b212 b222 b101 (neg2 b2) (neg2 b18)
  have b20 : ¬ v 20 := u15x0 (d20741 v h) b34 (neg2 b102) (neg2 b86) (neg2 b58) (neg2 b378) (neg2 b2) (neg2 b3) b60 b548 b444 b612 b81 (neg2 b18) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b7 : v 7 := u7x0 (d19084 v h) (neg2 b2) b222 b101 b212 (neg2 b18) b20
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b5 : ¬ v 5 := u3x1 (d18652 v h) (neg2 b35) (neg2 b7)
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b243 : v 243 := u3x2 (d18796 v h) (neg2 b100) b21
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b38 : v 38 := u8x0 (d20742 v h) (neg2 b95) b355 b307 (neg2 b102) (neg2 b86) b547 b548
  have b22 : v 22 := u10x0 (d20743 v h) b24 (neg2 b100) (neg2 b86) b603 b547 b604 b548 b444 b443
  have b27 : ¬ v 27 := u9x0 (d20586 v h) (neg2 b102) b34 b60 (neg2 b58) (neg2 b377) (neg2 b29) b612 (neg2 b9)
  have b19 : v 19 := u9x7 (d18748 v h) (neg2 b100) (neg2 b86) b337 b443 b444 b289 (neg2 b94) b27
  exact u4x4 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d20745 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b28 : v 28 := u2x1 (d18662 v h) (neg2 b580)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  exact u3x3 (d18646 v h) (neg2 b28) (neg2 b39) (neg2 b31)

theorem d20746 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b26 : v 26 := u7x0 (d20731 v h) b2 b60 b444 (neg2 b29) b608 (neg2 b9)
  have b3 : ¬ v 3 := u7x1 (d20735 v h) b2 b60 (neg2 b508) (neg2 b18) b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b543 : ¬ v 543 := u2x0 (d8449 v h) b3
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b27 : ¬ v 27 := u7x0 (d20727 v h) (neg2 b26) (neg2 b102) (neg2 b58) b60 (neg2 b508) (neg2 b9)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b17 : v 17 := u13x0 (d20733 v h) b27 (neg2 b26) b187 b189 (neg2 b93) b59 (neg2 b68) b576 b444 (neg2 b29) (neg2 b18) (neg2 b9)
  have b79 : ¬ v 79 := u14x0 (d20728 v h) b292 b340 b78 b310 b358 b159 b158 (neg2 b93) (neg2 b85) b543 b544 (neg2 b18) (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b4 : ¬ v 4 := u4x0 h.g2.c208 (neg2 b14) (neg2 b26) (neg2 b31)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b610 : v 610 := u6x4 (d4432 v h) (neg2 b58) b375 b608 b25 (neg2 b101)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d20747 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ v 38 ∨ v 584 ∨ v 24 ∨ v 40 ∨ ¬ v 100 ∨ ¬ v 95 ∨ ¬ v 58 ∨ v 604 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b365 : ¬ v 365 := u3x1 h.g32.c2783 (neg2 b550) b24
  have b586 : ¬ v 586 := u3x0 h.g36.c3161 (neg2 b353) b38
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b317 : ¬ v 317 := u6x1 (d10222 v h) b40 b586 (neg2 b95) b584 b583
  exact u5x5 (d10255 v h) b317 (neg2 b100) b604 b603 b606

theorem d20748 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 584 ∨ v 24 ∨ v 40 ∨ ¬ v 100 ∨ ¬ v 95 ∨ ¬ v 86 ∨ ¬ v 58 ∨ v 604 ∨ v 548 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b550 : ¬ v 550 := u9x0 (d20747 v h) b38 b584 b24 b40 (neg2 b100) (neg2 b95) (neg2 b58) b604
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b317 : ¬ v 317 := u6x1 (d10149 v h) b24 (neg2 b86) b548 b547 b550
  have b586 : v 586 := u6x2 (d10216 v h) b38 (neg2 b305) (neg2 b95) b584 b583
  have b606 : v 606 := u5x4 (d10255 v h) b317 (neg2 b100) b604 b603
  have b365 : ¬ v 365 := u3x1 h.g36.c3162 (neg2 b586) b40
  exact u2x2 h.g38.c3370 (neg2 b606) b365

theorem d20749 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b2 : v 2 := u6x0 (d20746 v h) b60 (neg2 b508) (neg2 b18) b21 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b69 : ¬ v 69 := u8x0 (d20738 v h) (neg2 b2) b60 b576 b444 (neg2 b508) (neg2 b18) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b101 : ¬ v 101 := u9x0 (d20739 v h) (neg2 b379) (neg2 b377) b26 b60 b444 (neg2 b29) b608 (neg2 b9)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b136 : v 136 := u6x2 (d17854 v h) (neg2 b208) b26 b6 b444 (neg2 b68)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b5 : ¬ v 5 := u8x7 (d5641 v h) (neg2 b136) b580 (neg2 b94) b6 b26 b10 (neg2 b9)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b604 : ¬ v 604 := u3x0 h.g38.c3359 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b102 : ¬ v 102 := u8x1 (d20744 v h) b11 (neg2 b3) b60 (neg2 b508) (neg2 b18) b21 (neg2 b9)
  have b34 : ¬ v 34 := u6x0 (d20740 v h) b212 b222 b101 (neg2 b2) (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b7 : v 7 := u5x1 (d18735 v h) (neg2 b136) b214 b213 b212
  have b40 : ¬ v 40 := u3x1 (d18664 v h) (neg2 b7) (neg2 b15)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b22 : v 22 := u10x0 (d20743 v h) b24 (neg2 b100) (neg2 b86) b603 b547 b604 b548 b444 b443
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b38 : v 38 := u10x0 (d20748 v h) b584 b24 b40 (neg2 b100) (neg2 b95) (neg2 b86) (neg2 b58) b604 b548
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b27 : v 27 := u9x8 (d18748 v h) (neg2 b100) (neg2 b86) b337 b443 b444 b289 (neg2 b94) b19
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b586 : v 586 := u6x2 (d10221 v h) (neg2 b281) b34 (neg2 b95) b584 b583
  exact u3x3 h.g36.c3157 (neg2 b586) (neg2 b329) b34

theorem d20750 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 508 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : v 2 := u6x0 (d20746 v h) b60 (neg2 b508) (neg2 b18) b21 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b69 : ¬ v 69 := u8x0 (d20738 v h) (neg2 b2) b60 b576 b444 (neg2 b508) (neg2 b18) (neg2 b9)
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b101 : ¬ v 101 := u9x0 (d20739 v h) (neg2 b379) (neg2 b377) b26 b60 b444 (neg2 b29) b608 (neg2 b9)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b11 : v 11 := u6x0 (d20749 v h) b60 (neg2 b508) (neg2 b18) b21 (neg2 b9)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b27 : v 27 := u11x5 (d18136 v h) b22 b30 b548 b580 (neg2 b94) (neg2 b86) b444 b579 b547 b443
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b582 : v 582 := u6x2 (d10213 v h) (neg2 b281) b26 b579 (neg2 b94) b580
  exact u3x3 h.g35.c3116 (neg2 b582) (neg2 b329) b26

theorem d20751 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b60 : v 60 := u5x0 (d20750 v h) (neg2 b508) (neg2 b18) b21 (neg2 b9)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b13 : v 13 := u14x1 (d20161 v h) (neg2 b34) (neg2 b102) (neg2 b93) (neg2 b17) b20 b59 b576 b612 (neg2 b63) b2 (neg2 b58) (neg2 b18) (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b5 : ¬ v 5 := u10x8 (d20091 v h) (neg2 b13) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b9)
  have b79 : v 79 := u13x6 (d18357 v h) b100 b19 b292 b340 b27 b189 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  exact u7x7 (d18764 v h) (neg2 b79) (neg2 b93) b19 b340 b292 b6 (neg2 b85)

theorem d20752 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 213 ∨ v 2 ∨ v 60 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b608 : v 608 := u7x5 (d20731 v h) b26 b2 b60 b444 (neg2 b29) (neg2 b9)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : v 212 := u6x2 (d20653 v h) (neg2 b608) b213 (neg2 b29) (neg2 b58) (neg2 b9)
  exact u2x2 h.g12.c1061 (neg2 b212) b87

theorem d20754 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 27 ∨ v 2 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b20 : v 20 := u6x0 (d20152 v h) b19 b508 b21 (neg2 b58) b444
  have b78 : ¬ v 78 := u8x0 (d18746 v h) b340 b444 b19 b292 (neg2 b85) (neg2 b93) b6
  have b79 : ¬ v 79 := u7x0 (d18764 v h) (neg2 b93) b19 b340 b292 b6 (neg2 b85)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b5 : v 5 := u13x9 (d18357 v h) b100 b19 b292 b340 b27 b189 b79 (neg2 b58) b443 (neg2 b29) b444 (neg2 b9)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35) (neg2 b38)

theorem d20755 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 2 ∨ v 60 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b26 : v 26 := u7x0 (d20752 v h) b213 b2 b60 (neg2 b58) b444 (neg2 b9)
  have b19 : v 19 := u7x0 (d20754 v h) b27 b2 b444 (neg2 b18) b21 (neg2 b9)
  have b20 : ¬ v 20 := u3x1 (d18713 v h) (neg2 b35) (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g4.c338 (neg2 b19) (neg2 b33) (neg2 b35)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  exact u13x13 (d20733 v h) b17 b27 (neg2 b26) b187 b189 (neg2 b93) b59 (neg2 b68) b576 b444 (neg2 b29) (neg2 b18) (neg2 b9)

theorem d20756 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 60 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : v 27 := u7x0 (d20755 v h) b2 b60 b444 (neg2 b18) b21 (neg2 b9)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  exact u5x5 (d9714 v h) b59 (neg2 b376) b385 b386 b2

theorem d20757 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 29 ∨ v 27 ∨ v 60 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : v 2 := u6x0 (d20756 v h) b60 b444 (neg2 b18) b21 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b608 : v 608 := u9x7 (d20739 v h) (neg2 b101) (neg2 b379) (neg2 b377) b26 b60 b444 (neg2 b29) (neg2 b9)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b212 : v 212 := u6x2 (d20653 v h) (neg2 b608) b213 (neg2 b29) (neg2 b58) (neg2 b9)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b37 : ¬ v 37 := u3x1 (d18722 v h) (neg2 b28) (neg2 b29)
  have b576 : ¬ v 576 := u4x2 (d19006 v h) (neg2 b28) (neg2 b66) (neg2 b32)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b78 : v 78 := u5x1 (d18841 v h) b26 b154 b152 b153
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b17 : ¬ v 17 := u4x0 h.g4.c338 (neg2 b19) (neg2 b33) (neg2 b35)
  have b86 : ¬ v 86 := u10x4 (d20451 v h) b37 b21 b301 b349 (neg2 b102) b303 b351 b508 b507
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  exact u9x9 (d20385 v h) b86 b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)

theorem d20758 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 177 ∨ v 19 ∨ v 301 ∨ v 349 ∨ ¬ v 86 ∨ ¬ v 29 ∨ v 444 ∨ v 508 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b5 : v 5 := u13x11 (d20035 v h) b21 b508 b243 (neg2 b29) b575 b507 (neg2 b93) b177 b443 b444 b19 (neg2 b9)
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  exact u4x4 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35) (neg2 b37)

theorem d20759 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 19 ∨ v 289 ∨ v 337 ∨ v 212 ∨ ¬ v 86 ∨ v 26 ∨ ¬ v 29 ∨ v 27 ∨ v 60 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b608 : v 608 := u9x7 (d20739 v h) (neg2 b101) (neg2 b379) (neg2 b377) b26 b60 b444 (neg2 b29) (neg2 b9)
  have b94 : ¬ v 94 := u9x3 (d19105 v h) (neg2 b86) (neg2 b101) b27 b337 b443 b444 b289 b19
  have b213 : v 213 := u6x1 (d20653 v h) (neg2 b608) b212 (neg2 b29) (neg2 b58) (neg2 b9)
  exact u2x2 h.g12.c1064 (neg2 b213) b94

theorem d20760 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 29 ∨ v 27 ∨ v 60 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b2 : v 2 := u6x0 (d20756 v h) b60 b444 (neg2 b18) b21 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b173 : ¬ v 173 := u8x0 (d20757 v h) (neg2 b29) b27 b60 b444 (neg2 b18) b21 (neg2 b9)
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d20152 v h) b19 b508 b21 (neg2 b58) b444
  have b63 : ¬ v 63 := u6x0 (d20219 v h) b508 b19 b21 (neg2 b58) b444
  have b17 : ¬ v 17 := u7x3 (d19288 v h) b63 b21 (neg2 b376) (neg2 b18) b444 (neg2 b20)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b548 : v 548 := u8x0 (d18397 v h) b7 (neg2 b86) b17 b19 (neg2 b58) (neg2 b378) b444
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b93 : ¬ v 93 := u11x0 (d20758 v h) b177 b19 b301 b349 (neg2 b86) (neg2 b29) b444 b508 b21 (neg2 b9)
  have b101 : ¬ v 101 := u13x0 (d20759 v h) b19 b289 b337 b212 (neg2 b86) b26 (neg2 b29) b27 b60 (neg2 b58) b444 (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b213 : v 213 := u5x0 (d18869 v h) b7 (neg2 b58) b214 b212
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b5 : v 5 := u12x8 (d18441 v h) b27 b19 b93 (neg2 b86) (neg2 b94) b79 (neg2 b58) b443 (neg2 b29) b444 (neg2 b9)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b582 : v 582 := u7x1 (d20652 v h) (neg2 b213) (neg2 b281) b26 (neg2 b29) b579 (neg2 b9)
  exact u3x3 h.g35.c3116 (neg2 b582) (neg2 b329) b26

theorem d20761 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 27 ∨ v 60 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u6x0 (d20756 v h) b60 b444 (neg2 b18) b21 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b173 : ¬ v 173 := u8x0 (d20757 v h) (neg2 b29) b27 b60 b444 (neg2 b18) b21 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : v 19 := u8x0 (d20760 v h) (neg2 b29) b27 b60 b444 (neg2 b18) b21 (neg2 b9)
  have b20 : ¬ v 20 := u3x1 (d18713 v h) (neg2 b35) (neg2 b19)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b8 : ¬ v 8 := u10x1 (d18416 v h) b137 b508 b138 b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b9)
  have b17 : ¬ v 17 := u4x0 h.g4.c338 (neg2 b19) (neg2 b33) (neg2 b35)
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b275 : ¬ v 275 := u9x1 (d17389 v h) b17 b509 (neg2 b86) b443 b548 b507 b444 b508
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d20762 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 60 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u6x0 (d20756 v h) b60 b444 (neg2 b18) b21 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : ¬ v 29 := u7x0 (d20761 v h) b27 b60 b444 (neg2 b18) b21 (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b173 : ¬ v 173 := u4x0 (d15156 v h) b27 b21 b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b136 : v 136 := u3x2 (d18962 v h) b137 b138
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b34 : ¬ v 34 := u6x0 (d20740 v h) b212 b222 b101 (neg2 b2) (neg2 b18)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g1.c99 (neg2 b9) (neg2 b35) (neg2 b37)
  have b20 : v 20 := u7x6 (d19084 v h) b7 (neg2 b2) b222 b101 b212 (neg2 b18)
  have b213 : v 213 := u5x0 (d18869 v h) b7 (neg2 b58) b214 b212
  have b8 : ¬ v 8 := u10x1 (d18416 v h) b137 b508 b138 b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b9)
  have b17 : ¬ v 17 := u7x3 (d19288 v h) b63 b21 (neg2 b376) (neg2 b18) b444 (neg2 b20)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b548 : v 548 := u8x0 (d18397 v h) b7 (neg2 b86) b17 b19 (neg2 b58) (neg2 b378) b444
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b65 : ¬ v 65 := u3x1 h.g32.c2766 (neg2 b548) b23
  have b359 : ¬ v 359 := u5x1 (d10125 v h) b39 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : ¬ v 287 := u6x1 (d10212 v h) b27 b582 b579 (neg2 b94) b580
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d20763 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 2 ∨ v 60 ∨ ¬ v 58 ∨ v 207 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b101 : ¬ v 101 := u9x5 (d20632 v h) (neg2 b377) b608 (neg2 b27) (neg2 b379) b26 (neg2 b29) b60 (neg2 b9)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b94 : ¬ v 94 := u6x4 (d10213 v h) (neg2 b281) b26 b582 b579 b580
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d20764 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b2 : v 2 := u6x0 (d20756 v h) b60 b444 (neg2 b18) b21 (neg2 b9)
  have b27 : v 27 := u6x0 (d20762 v h) b60 b444 (neg2 b18) b21 (neg2 b9)
  have b29 : ¬ v 29 := u7x0 (d20763 v h) (neg2 b27) (neg2 b2) b60 (neg2 b58) b207 (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u3x2 (d18962 v h) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b5 : ¬ v 5 := u4x0 h.g1.c99 (neg2 b9) (neg2 b35) (neg2 b37)
  have b8 : ¬ v 8 := u10x1 (d18416 v h) b137 b508 b138 b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b9)
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b352 : v 352 := u6x4 (d18917 v h) (neg2 b347) b351 b21 (neg2 b86) b349
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b104 : v 104 := u2x1 h.g21.c1878 (neg2 b352)
  exact u3x3 (d18811 v h) (neg2 b104) b53 b243

theorem d20765 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b60 : v 60 := u5x0 (d20764 v h) b444 (neg2 b18) b21 (neg2 b9)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b19 : v 19 := u7x0 (d20754 v h) b27 b2 b444 (neg2 b18) b21 (neg2 b9)
  have b20 : ¬ v 20 := u3x1 (d18713 v h) (neg2 b35) (neg2 b19)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b17 : v 17 := u13x0 (d20733 v h) b27 (neg2 b26) b187 b189 (neg2 b93) b59 (neg2 b68) b576 b444 (neg2 b29) (neg2 b18) (neg2 b9)
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b5 : v 5 := u7x1 (d17801 v h) b33 b508 b444 b21 (neg2 b58) b443
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  exact u11x11 (d20332 v h) b27 b7 (neg2 b13) b20 (neg2 b173) b187 (neg2 b85) (neg2 b58) b444 b443 (neg2 b9)

theorem d20766 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b60 : v 60 := u5x0 (d20764 v h) b444 (neg2 b18) b21 (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b27 : v 27 := u5x0 (d20765 v h) b444 (neg2 b18) b21 (neg2 b9)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u6x0 (d20152 v h) b19 b508 b21 (neg2 b58) b444
  have b63 : ¬ v 63 := u6x0 (d20219 v h) b508 b19 b21 (neg2 b58) b444
  have b177 : v 177 := u13x7 (d20035 v h) b21 b508 b243 (neg2 b29) b575 b507 (neg2 b93) b443 b444 b19 b5 (neg2 b9)
  have b323 : v 323 := u7x0 (d20050 v h) b2 (neg2 b60) (neg2 b58) b59 (neg2 b27) b5
  have b17 : ¬ v 17 := u7x3 (d19288 v h) b63 b21 (neg2 b376) (neg2 b18) b444 (neg2 b20)
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547 b550

theorem d20767 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b444 : v 444 := u4x0 (d20766 v h) (neg2 b18) b21 (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  exact u8x8 (d6313 v h) b21 b136 b507 (neg2 b444) b6 b19 (neg2 b18) b10

theorem d20768 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b444 : v 444 := u4x0 (d20766 v h) (neg2 b18) b21 (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b507 : v 507 := u8x2 (d6313 v h) b21 b136 (neg2 b444) b6 b19 (neg2 b18) b10
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  exact u3x3 h.g29.c2545 (neg2 b507) (neg2 b376) b34

theorem d20769 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u4x0 (d20751 v h) (neg2 b18) b21 (neg2 b9)
  have b444 : v 444 := u4x0 (d20766 v h) (neg2 b18) b21 (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b2 : v 2 := u4x0 (d20767 v h) (neg2 b18) b21 (neg2 b9)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b69 : ¬ v 69 := u4x0 (d20768 v h) (neg2 b18) b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b17 : ¬ v 17 := u8x5 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b68) (neg2 b18)
  have b323 : v 323 := u11x0 (d20069 v h) b7 b17 b63 b21 (neg2 b68) (neg2 b58) (neg2 b20) (neg2 b61) b19 (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b136 : v 136 := u8x1 (d6313 v h) b21 b507 (neg2 b444) b6 b19 (neg2 b18) b10
  have b5 : v 5 := u6x3 (d20490 v h) b275 b7 (neg2 b35) (neg2 b58) (neg2 b61)
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d20770 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 444 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b27 : v 27 := u4x0 (d20631 v h) (neg2 b69) b444 (neg2 b9)
  have b508 : v 508 := u5x3 (d20634 v h) (neg2 b69) b444 b21 (neg2 b9)
  have b33 : v 33 := u6x5 (d19506 v h) b6 (neg2 b27) (neg2 b69) b10 b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b78 : ¬ v 78 := u7x0 (d20737 v h) (neg2 b101) (neg2 b27) b26 b60 (neg2 b508) (neg2 b9)
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b19 : ¬ v 19 := u4x0 h.g3.c324 (neg2 b22) (neg2 b27) (neg2 b30)
  exact u13x13 (d20037 v h) b576 (neg2 b508) b11 b59 (neg2 b102) (neg2 b93) b17 (neg2 b84) (neg2 b27) b443 b444 b19 b5

theorem d20771 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 26 ∨ v 27 ∨ ¬ v 4 ∨ v 184 ∨ v 189 ∨ v 187 ∨ v 182 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b26) (neg2 b31)

theorem d20772 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 60 ∨ v 2 ∨ v 444 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u4x0 (d20770 v h) b444 b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  have b27 : ¬ v 27 := u8x0 (d20626 v h) b60 b18 (neg2 b58) b444 (neg2 b377) (neg2 b29) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b26 : v 26 := u7x0 (d20752 v h) b213 b2 b60 (neg2 b58) b444 (neg2 b9)
  have b79 : v 79 := u9x0 (d20771 v h) (neg2 b26) b27 (neg2 b4) b184 b189 b187 b182 b6
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b19 : v 19 := u7x0 (d20326 v h) (neg2 b63) b576 b2 b444 b18 b10
  have b5 : ¬ v 5 := u4x0 h.g0.c44 (neg2 b11) (neg2 b19) (neg2 b22)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  exact u10x10 (d18055 v h) b23 b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443

theorem d20773 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 2 ∨ v 444 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u4x0 (d20770 v h) b444 b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  have b27 : ¬ v 27 := u8x0 (d20626 v h) b60 b18 (neg2 b58) b444 (neg2 b377) (neg2 b29) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b26 : v 26 := u7x0 (d20752 v h) b213 b2 b60 (neg2 b58) b444 (neg2 b9)
  have b79 : v 79 := u9x0 (d20771 v h) (neg2 b26) b27 (neg2 b4) b184 b189 b187 b182 b6
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b508 : ¬ v 508 := u6x0 (d20772 v h) b60 b2 b444 b21 (neg2 b9)
  have b19 : v 19 := u7x2 (d18764 v h) (neg2 b79) (neg2 b93) b340 b292 b6 (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  exact u7x7 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b33 b373

theorem d20774 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 323 ∨ ¬ v 63 ∨ v 27 ∨ ¬ v 26 ∨ v 544 ∨ v 184 ∨ v 189 ∨ v 187 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 444 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b4 : ¬ v 4 := u9x3 (d20771 v h) b79 (neg2 b26) b27 b184 b189 b187 b182 b6
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u5x5 (d10426 v h) (neg2 b63) b10 b414 b413 b411

theorem d20775 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 27 ∨ ¬ v 60 ∨ v 544 ∨ v 184 ∨ v 2 ∨ v 59 ∨ ¬ v 68 ∨ v 444 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b19 : v 19 := u7x0 (d20326 v h) (neg2 b63) b576 b2 b444 b18 b10
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b20 : ¬ v 20 := u3x1 (d18713 v h) (neg2 b35) (neg2 b19)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b17 : v 17 := u14x0 (d20774 v h) (neg2 b323) (neg2 b63) b27 (neg2 b26) b544 b184 b189 b187 (neg2 b85) (neg2 b68) b444 b18 (neg2 b9)
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b7 : v 7 := u10x3 (d20228 v h) (neg2 b34) b584 b33 b20 b59 (neg2 b508) b2 (neg2 b58) (neg2 b9)
  have b275 : ¬ v 275 := u5x0 (d19699 v h) (neg2 b323) b33 b612 b584
  have b5 : ¬ v 5 := u3x1 (d18652 v h) (neg2 b35) (neg2 b7)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b51 : ¬ v 51 := u7x0 (d19912 v h) b385 (neg2 b35) (neg2 b7) b59 (neg2 b34) (neg2 b376)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2092 (neg2 b390) b51

theorem d20776 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 27 ∨ v 2 ∨ v 444 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u4x0 (d20770 v h) b444 b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b60 : v 60 := u5x0 (d20773 v h) b2 b444 b21 (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b508 : ¬ v 508 := u11x0 (d20775 v h) b27 (neg2 b60) b544 b184 b2 b59 (neg2 b68) b444 b18 (neg2 b9)
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b5 : v 5 := u9x6 (d20385 v h) b86 b79 b27 b179 b189 (neg2 b29) (neg2 b58) (neg2 b9)
  have b4 : ¬ v 4 := u9x3 (d20771 v h) b79 (neg2 b26) b27 b184 b189 b187 b182 b6
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b8 : v 8 := u7x0 (d20187 v h) (neg2 b85) b544 b4 b508 (neg2 b58) b10
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b3 : v 3 := u7x4 (d20149 v h) b544 b22 b17 (neg2 b85) (neg2 b58) b444
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  exact u9x9 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)

theorem d20777 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 2 ∨ v 444 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b60 : v 60 := u5x0 (d20773 v h) b2 b444 b21 (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u4x0 (d20770 v h) b444 b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b508 : ¬ v 508 := u11x0 (d20775 v h) b27 (neg2 b60) b544 b184 b2 b59 (neg2 b68) b444 b18 (neg2 b9)
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b20 : ¬ v 20 := u3x1 (d18713 v h) (neg2 b35) (neg2 b19)
  have b17 : v 17 := u6x0 (d20776 v h) b27 b2 b444 b21 (neg2 b9)
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b5 : v 5 := u7x1 (d17801 v h) b33 b508 b444 b21 (neg2 b58) b443
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  exact u11x11 (d20332 v h) b27 b7 (neg2 b13) b20 (neg2 b173) b187 (neg2 b85) (neg2 b58) b444 b443 (neg2 b9)

theorem d20778 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 444 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u4x0 (d20770 v h) b444 b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b60 : v 60 := u5x0 (d20773 v h) b2 b444 b21 (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b27 : v 27 := u5x0 (d20777 v h) b2 b444 b21 (neg2 b9)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b323 : v 323 := u7x0 (d20050 v h) b2 (neg2 b60) (neg2 b58) b59 (neg2 b27) b5
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b17 : ¬ v 17 := u4x0 h.g4.c338 (neg2 b19) (neg2 b33) (neg2 b35)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b311 : ¬ v 311 := u6x1 (d10266 v h) b31 b610 b608 (neg2 b101) b607
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d20779 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 444 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b2 : v 2 := u4x0 (d20778 v h) b444 b21 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u4x0 (d20770 v h) b444 b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b137 : v 137 := u6x0 (d20616 v h) b18 b21 (neg2 b58) b61 (neg2 b9)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u4x3 (d15156 v h) (neg2 b173) b27 b21
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b608 : v 608 := u9x7 (d20739 v h) (neg2 b101) (neg2 b379) (neg2 b377) b26 b60 b444 (neg2 b29) (neg2 b9)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  exact u6x6 (d20653 v h) (neg2 b608) b213 b212 (neg2 b29) (neg2 b58) (neg2 b9)

theorem d20780 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u4x0 (d20770 v h) b444 b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b2 : v 2 := u4x0 (d20778 v h) b444 b21 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b27 : v 27 := u4x0 (d20779 v h) b444 b21 (neg2 b9)
  have b29 : ¬ v 29 := u8x6 (d20626 v h) (neg2 b27) b60 b18 (neg2 b58) b444 (neg2 b377) (neg2 b9)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b61 : v 61 := u6x4 (d20616 v h) b137 b18 b21 (neg2 b58) (neg2 b9)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b5 : ¬ v 5 := u4x0 h.g1.c99 (neg2 b9) (neg2 b35) (neg2 b37)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b275 : v 275 := u6x0 (d20490 v h) b7 (neg2 b35) b5 (neg2 b58) (neg2 b61)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d20781 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b444 : v 444 := u3x0 (d20780 v h) b21 (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b207 : ¬ v 207 := u4x0 (d19054 v h) (neg2 b3) (neg2 b137) (neg2 b69)
  have b33 : v 33 := u6x5 (d19506 v h) b6 (neg2 b27) (neg2 b69) b10 b18
  have b507 : v 507 := u8x5 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b18 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b208 : v 208 := u3x1 (d18967 v h) (neg2 b507) b207
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  have b243 : ¬ v 243 := u4x1 h.g41.c3888 (neg2 b173) (neg2 b444) (neg2 b507)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b39 : v 39 := u9x7 (d19620 v h) b90 b89 b576 b313 (neg2 b102) b575 b361 (neg2 b93)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  exact u8x8 (d7648 v h) b580 b7 (neg2 b84) b25 b31 b13 (neg2 b94) b1

theorem d20783 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 17 ∨ v 2 ∨ ¬ v 68 ∨ ¬ v 376 ∨ v 19 ∨ ¬ v 61 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b323 : ¬ v 323 := u8x0 (d15899 v h) b19 (neg2 b281) b17 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  exact u2x2 h.g23.c2079 (neg2 b386) b323

theorem d20784 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b68 : v 68 := u3x0 (d20781 v h) b21 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b444 : v 444 := u3x0 (d20780 v h) b21 (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b281 : ¬ v 281 := u8x0 (d20783 v h) b17 b2 (neg2 b68) (neg2 b376) b19 (neg2 b61) b18
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b8 : v 8 := u7x4 (d19418 v h) b281 b60 b6 (neg2 b378) (neg2 b377) (neg2 b35)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b3 : ¬ v 3 := u3x2 (d18658 v h) (neg2 b8) (neg2 b33)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b49 : ¬ v 49 := u4x2 h.g6.c534 (neg2 b33) (neg2 b35) (neg2 b51)
  exact u2x2 h.g25.c2207 (neg2 b418) b49

theorem d20785 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 173 ∨ v 26 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b2 : v 2 := u3x0 (d20784 v h) b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d20781 v h) b21 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b444 : v 444 := u3x0 (d20780 v h) b21 (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b136 : ¬ v 136 := u7x1 (d20688 v h) (neg2 b5) (neg2 b376) b576 b548 b18 (neg2 b9)
  have b78 : v 78 := u8x2 (d19602 v h) b26 b92 b34 b159 b154 (neg2 b27) (neg2 b35)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : ¬ v 85 := u10x9 (d15002 v h) (neg2 b78) b37 (neg2 b102) (neg2 b61) b303 b351 b508 b10 b507
  exact u2x2 h.g8.c760 (neg2 b137) b85

theorem d20786 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 25 ∨ ¬ v 94 ∨ v 26 ∨ v 17 ∨ ¬ v 68 ∨ v 580 ∨ v 60 ∨ ¬ v 444 ∨ v 21 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b347 : ¬ v 347 := u6x0 (d17572 v h) (neg2 b275) (neg2 b68) b17 b21 (neg2 b444)
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d20787 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 173 ∨ v 26 ∨ v 17 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u5x0 (d20785 v h) (neg2 b173) b26 b21 (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b444 : v 444 := u3x0 (d20780 v h) b21 (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b68 : v 68 := u3x0 (d20781 v h) b21 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b29 : ¬ v 29 := u9x0 (d20679 v h) (neg2 b58) (neg2 b379) (neg2 b27) b60 b576 b548 b18 (neg2 b9)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b2 : v 2 := u3x0 (d20784 v h) b21 (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b275 : ¬ v 275 := u11x0 (d20786 v h) b25 (neg2 b94) b26 b17 (neg2 b68) b580 b60 (neg2 b444) b21 b10
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b7 : v 7 := u6x1 (d20490 v h) b275 (neg2 b35) b5 (neg2 b58) (neg2 b61)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b78 : v 78 := u9x8 (d19593 v h) b158 (neg2 b7) b18 b148 (neg2 b2) b159 b149 (neg2 b20)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b281 : ¬ v 281 := u8x2 (d15899 v h) (neg2 b323) b19 b17 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  exact u7x7 (d19418 v h) b281 b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)

theorem d20788 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 26 ∨ v 17 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : v 68 := u3x0 (d20781 v h) b21 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b444 : v 444 := u3x0 (d20780 v h) b21 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b33 : ¬ v 33 := u6x0 (d20787 v h) (neg2 b173) b26 b17 b21 (neg2 b9)
  have b275 : ¬ v 275 := u6x0 (d20489 v h) b17 b33 (neg2 b68) b21 (neg2 b444)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20789 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b68 : v 68 := u3x0 (d20781 v h) b21 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b444 : v 444 := u3x0 (d20780 v h) b21 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b44 : ¬ v 44 := u10x0 (d19813 v h) (neg2 b281) b10 (neg2 b33) (neg2 b20) b414 (neg2 b444) b60 (neg2 b68) b18
  have b425 : v 425 := u4x0 (d18768 v h) b426 (neg2 b378) b8
  exact u2x2 h.g25.c2226 (neg2 b425) b44

theorem d20790 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 17 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b275 : ¬ v 275 := u6x0 (d20489 v h) b17 b33 (neg2 b68) b21 (neg2 b444)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20791 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u3x0 (d20784 v h) b21 (neg2 b9)
  have b68 : v 68 := u3x0 (d20781 v h) b21 (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b444 : v 444 := u3x0 (d20780 v h) b21 (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b33 : v 33 := u5x0 (d20790 v h) b17 (neg2 b68) (neg2 b444) b21
  have b3 : ¬ v 3 := u4x1 (d20789 v h) (neg2 b33) b21 (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b26 : v 26 := u5x1 (d20788 v h) (neg2 b173) b17 b21 (neg2 b9)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  exact u14x14 (d20062 v h) (neg2 b26) (neg2 b93) (neg2 b68) b63 b21 (neg2 b58) b59 b17 b34 b576 b548 (neg2 b61) b19 b5

theorem d20792 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20769 v h) b21 (neg2 b9)
  have b444 : v 444 := u3x0 (d20780 v h) b21 (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b68 : v 68 := u3x0 (d20781 v h) b21 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b17 : v 17 := u3x0 (d20791 v h) b21 (neg2 b9)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b3 : v 3 := u6x0 (d15407 v h) b508 (neg2 b58) b60 b10 b33
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  exact u7x7 (d15336 v h) (neg2 b329) (neg2 b281) b6 b576 b548 (neg2 b376) b18

theorem d20793 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b27 : v 27 := u4x0 (d20631 v h) (neg2 b69) b444 (neg2 b9)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b78 : v 78 := u8x1 (d19130 v h) (neg2 b21) b148 b26 b153 b99 (neg2 b29) b18
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  exact u9x9 (d20632 v h) (neg2 b377) b608 (neg2 b27) (neg2 b379) b26 (neg2 b101) (neg2 b29) b60 (neg2 b9)

theorem d20794 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b608 : v 608 := u7x5 (d20731 v h) b26 b2 b60 b444 (neg2 b29) (neg2 b9)
  have b213 : v 213 := u7x1 (d20752 v h) b26 b2 b60 (neg2 b58) b444 (neg2 b9)
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b27 : ¬ v 27 := u3x2 (d18725 v h) (neg2 b28) (neg2 b35)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d20795 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 2 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : ¬ v 27 := u8x0 (d20626 v h) b60 b18 (neg2 b58) b444 (neg2 b377) (neg2 b29) (neg2 b9)
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  exact u10x10 (d18738 v h) (neg2 b85) b19 b443 b292 b289 (neg2 b93) b337 b6 b444 b340

theorem d20796 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 2 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b79 : ¬ v 79 := u5x4 (d18876 v h) b147 b148 b18 b149
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b19 : v 19 := u10x1 (d18738 v h) (neg2 b85) b443 b292 b289 (neg2 b93) b337 b6 b444 b340
  have b20 : ¬ v 20 := u3x1 (d18713 v h) (neg2 b35) (neg2 b19)
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : v 179 := u9x3 (d20385 v h) b86 b79 b27 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  exact u2x2 h.g10.c929 (neg2 b179) b100

theorem d20797 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b60 : v 60 := u4x0 (d20795 v h) b2 b444 (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b27 : v 27 := u4x0 (d20796 v h) b2 b444 (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b8 : v 8 := u9x2 (d19224 v h) b19 b411 b444 b576 (neg2 b93) b18 b443 b575
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  exact u10x10 (d15222 v h) (neg2 b26) (neg2 b27) (neg2 b29) (neg2 b60) b5 b508 (neg2 b68) b444 b33 b59

theorem d20798 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 27 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b2 : v 2 := u3x0 (d20797 v h) b444 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b101 : ¬ v 101 := u6x3 (d20635 v h) b26 b608 b27 b444 b6
  have b78 : v 78 := u7x0 (d20624 v h) b26 b18 (neg2 b21) b444 (neg2 b508) (neg2 b9)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b136 : v 136 := u6x2 (d17854 v h) (neg2 b208) b26 b6 b444 (neg2 b68)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b5 : ¬ v 5 := u8x7 (d5641 v h) (neg2 b136) b580 (neg2 b94) b6 b26 b10 (neg2 b9)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b93 : v 93 := u12x2 (d18441 v h) b27 b19 (neg2 b86) (neg2 b94) b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b17 : v 17 := u12x5 (d18613 v h) (neg2 b29) (neg2 b86) (neg2 b94) b79 (neg2 b58) b27 b443 b444 b19 b5 (neg2 b9)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d20799 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 27 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b2 : v 2 := u3x0 (d20797 v h) b444 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b608 : v 608 := u6x1 (d20635 v h) b26 b27 (neg2 b101) b444 b6
  have b78 : v 78 := u8x1 (d19130 v h) (neg2 b21) b148 b26 b153 b99 (neg2 b29) b18
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b576 : ¬ v 576 := u4x2 (d19006 v h) (neg2 b28) (neg2 b66) (neg2 b32)
  exact u9x9 (d20358 v h) (neg2 b173) b19 b411 b575 b576 (neg2 b2) b444 b18 (neg2 b9)

theorem d20800 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 29 ∨ v 27 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b2 : v 2 := u3x0 (d20797 v h) b444 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b173 : ¬ v 173 := u4x0 (d20799 v h) b27 b444 (neg2 b9)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b101 : ¬ v 101 := u13x0 (d20759 v h) b19 b289 b337 b212 (neg2 b86) b26 (neg2 b29) b27 b60 (neg2 b58) b444 (neg2 b9)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  exact u12x12 (d18613 v h) (neg2 b29) (neg2 b86) (neg2 b94) b79 (neg2 b58) b17 b27 b443 b444 b19 b5 (neg2 b9)

theorem d20801 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 27 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b2 : v 2 := u3x0 (d20797 v h) b444 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b173 : ¬ v 173 := u4x0 (d20799 v h) b27 b444 (neg2 b9)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b101 : ¬ v 101 := u13x0 (d20759 v h) b19 b289 b337 b212 (neg2 b86) b26 (neg2 b29) b27 b60 (neg2 b58) b444 (neg2 b9)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : ¬ v 20 := u5x0 (d20800 v h) (neg2 b29) b27 b444 (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b5 : ¬ v 5 := u7x0 (d20688 v h) (neg2 b136) (neg2 b376) b576 b548 b18 (neg2 b9)
  exact u12x12 (d18441 v h) b27 b19 b93 (neg2 b86) (neg2 b94) b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)

theorem d20802 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 27 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b173 : ¬ v 173 := u4x0 (d20799 v h) b27 b444 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b508 : ¬ v 508 := u4x0 (d20798 v h) b27 b444 (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b2 : v 2 := u3x0 (d20797 v h) b444 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b347 : ¬ v 347 := u12x0 (d17367 v h) (neg2 b21) (neg2 b86) b138 (neg2 b68) b59 (neg2 b8) (neg2 b2) (neg2 b20) b7 (neg2 b378) b444
  have b429 : v 429 := u12x1 (d17368 v h) b18 (neg2 b21) (neg2 b86) b138 (neg2 b68) b59 (neg2 b8) (neg2 b20) b7 (neg2 b378) b444
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u2x1 h.g25.c2236 (neg2 b429)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20803 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b2 : v 2 := u3x0 (d20797 v h) b444 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : ¬ v 173 := u4x0 (d20799 v h) b27 b444 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  have b29 : ¬ v 29 := u4x0 (d20801 v h) b27 b444 (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u9x3 (d18345 v h) (neg2 b94) b19 b27 b79 b289 b337 b443 b444
  have b100 : ¬ v 100 := u9x0 (d18748 v h) (neg2 b86) b337 b443 b444 b289 (neg2 b94) b19 b27
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b20 : ¬ v 20 := u4x0 (d20802 v h) b27 b444 (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b17 : v 17 := u9x2 (d17699 v h) (neg2 b86) b20 b19 b444 (neg2 b21) (neg2 b58) b443 b59
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  have b5 : ¬ v 5 := u7x0 (d20688 v h) (neg2 b136) (neg2 b376) b576 b548 b18 (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b182 : v 182 := u5x2 (d18892 v h) b183 b184 b79 b6
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b7 : ¬ v 7 := u4x0 h.g0.c20 (neg2 b11) (neg2 b8) (neg2 b12)
  exact u5x5 (d18735 v h) (neg2 b136) b7 b214 b213 b212

theorem d20804 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b2 : v 2 := u3x0 (d20797 v h) b444 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : v 27 := u3x0 (d20803 v h) b444 (neg2 b9)
  have b29 : ¬ v 29 := u8x6 (d20626 v h) (neg2 b27) b60 b18 (neg2 b58) b444 (neg2 b377) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b347 : ¬ v 347 := u12x0 (d17367 v h) (neg2 b21) (neg2 b86) b138 (neg2 b68) b59 (neg2 b8) (neg2 b2) (neg2 b20) b7 (neg2 b378) b444
  have b429 : v 429 := u12x1 (d17368 v h) b18 (neg2 b21) (neg2 b86) b138 (neg2 b68) b59 (neg2 b8) (neg2 b20) b7 (neg2 b378) b444
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u2x1 h.g25.c2236 (neg2 b429)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20805 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 548 ∨ v 576 ∨ v 19 ∨ v 18 ∨ ¬ v 68 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : ¬ v 335 := u8x4 (d15295 v h) b19 b548 b576 (neg2 b281) (neg2 b68) b444 b18
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d20806 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u3x0 (d20793 v h) b444 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20794 v h) b444 (neg2 b9)
  have b2 : v 2 := u3x0 (d20797 v h) b444 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b27 : v 27 := u3x0 (d20803 v h) b444 (neg2 b9)
  have b29 : ¬ v 29 := u8x6 (d20626 v h) (neg2 b27) b60 b18 (neg2 b58) b444 (neg2 b377) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  have b20 : ¬ v 20 := u3x0 (d20804 v h) b444 (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b281 : ¬ v 281 := u8x0 (d20805 v h) b548 b576 b19 b18 (neg2 b68) b444 b443
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b509 : ¬ v 509 := u10x2 (d17403 v h) (neg2 b329) b18 (neg2 b86) b547 b575 b443 b548 b576 b444
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d20807 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b17 : ¬ v 17 := u7x1 (d20240 v h) (neg2 b20) b2 (neg2 b21) (neg2 b58) (neg2 b18) b10
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u9x9 (d17612 v h) (neg2 b9) (neg2 b18) b393 b385 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)

theorem d20808 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b18 : ¬ v 18 := u2x0 (d20807 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b92 : ¬ v 92 := u5x1 (d11358 v h) b6 b2 (neg2 b61) b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b29 : ¬ v 29 := u9x0 (d20679 v h) (neg2 b58) (neg2 b379) (neg2 b27) b60 b576 b548 b18 (neg2 b9)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b281 : ¬ v 281 := u8x0 (d20783 v h) b17 b2 (neg2 b68) (neg2 b376) b19 (neg2 b61) b18
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b8 : v 8 := u7x4 (d19418 v h) b281 b60 b6 (neg2 b378) (neg2 b377) (neg2 b35)
  have b78 : ¬ v 78 := u10x0 (d15002 v h) b37 (neg2 b102) (neg2 b61) b303 b351 b508 b10 b507 (neg2 b85)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b3 : ¬ v 3 := u3x2 (d18658 v h) (neg2 b8) (neg2 b33)
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  exact u4x4 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d20809 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 508 ∨ v 68 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u6x6 (d19465 v h) (neg2 b411) (neg2 b61) b374 b375 (neg2 b508) b373

theorem d20810 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 94 ∨ ¬ v 13 ∨ ¬ v 29 ∨ v 68 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u2x0 (d20808 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b18 : ¬ v 18 := u2x0 (d20807 v h) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b411 : ¬ v 411 := u4x0 (d20809 v h) (neg2 b508) b68 (neg2 b9)
  have b4 : v 4 := u12x6 (d14900 v h) b26 (neg2 b94) b411 b576 b580 (neg2 b29) b544 (neg2 b21) b579 b18 (neg2 b69)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b101 : v 101 := u7x5 (d19791 v h) (neg2 b4) (neg2 b2) b217 b212 b8 b7
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b78 : ¬ v 78 := u7x0 (d20737 v h) (neg2 b101) (neg2 b27) b26 b60 (neg2 b508) (neg2 b9)
  have b184 : v 184 := u5x1 (d18892 v h) b183 b182 b79 b6
  have b99 : v 99 := u10x8 (d19394 v h) (neg2 b35) (neg2 b21) (neg2 b27) b78 b92 b148 b18 (neg2 b29) (neg2 b20)
  exact u2x2 h.g11.c944 (neg2 b184) (neg2 b99)

theorem d20811 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 508 ∨ ¬ v 13 ∨ ¬ v 208 ∨ v 68 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b18 : ¬ v 18 := u2x0 (d20807 v h) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u2x0 (d20808 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b184 : ¬ v 184 := u2x0 h.g11.c944 (neg2 b99)
  have b243 : v 243 := u3x1 (d18847 v h) (neg2 b99) b10
  have b352 : ¬ v 352 := u3x0 h.g21.c1880 (neg2 b99) b10
  have b304 : ¬ v 304 := u3x0 h.g17.c1508 (neg2 b99) b10
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b507 : ¬ v 507 := u3x0 (d18718 v h) (neg2 b243) (neg2 b208)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  exact u8x8 (d19582 v h) b4 (neg2 b85) b8 b544 b63 b10 b60 b507

theorem d20812 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b18 : ¬ v 18 := u2x0 (d20807 v h) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b2 : v 2 := u2x0 (d20808 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b98 : v 98 := u7x0 (d19573 v h) (neg2 b21) b118 b25 (neg2 b29) b58 (neg2 b69)
  have b208 : v 208 := u8x4 (d20038 v h) (neg2 b21) b25 (neg2 b29) b118 (neg2 b69) b58 (neg2 b20)
  have b13 : v 13 := u5x1 (d19561 v h) (neg2 b98) b79 (neg2 b35) (neg2 b84)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b508 : ¬ v 508 := u6x0 (d20810 v h) (neg2 b94) (neg2 b13) (neg2 b29) b68 (neg2 b9)
  have b99 : ¬ v 99 := u6x0 (d20811 v h) b508 (neg2 b13) (neg2 b208) b68 (neg2 b9)
  have b78 : v 78 := u10x3 (d19394 v h) (neg2 b35) (neg2 b21) (neg2 b27) b92 b148 b18 (neg2 b29) b99 (neg2 b20)
  have b4 : v 4 := u13x6 (d19495 v h) (neg2 b21) (neg2 b94) (neg2 b69) b153 b26 b580 b576 b544 b579 b99 b18 (neg2 b29)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b101 : v 101 := u7x5 (d19791 v h) (neg2 b4) (neg2 b2) b217 b212 b8 b7
  exact u9x9 (d20632 v h) (neg2 b377) b608 (neg2 b27) (neg2 b379) b26 (neg2 b101) (neg2 b29) b60 (neg2 b9)

theorem d20813 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : v 2 := u2x0 (d20808 v h) (neg2 b9)
  have b18 : ¬ v 18 := u2x0 (d20807 v h) (neg2 b9)
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b29 : ¬ v 29 := u3x0 (d20812 v h) b58 (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b4 : ¬ v 4 := u7x0 (d19791 v h) (neg2 b2) b217 b212 b8 b101 b7
  have b213 : v 213 := u4x0 (d18868 v h) b7 b214 b212
  have b507 : v 507 := u9x8 (d19581 v h) b4 (neg2 b85) b60 (neg2 b379) b8 b544 b508 b10
  have b34 : v 34 := u9x5 (d19291 v h) b92 b243 (neg2 b20) b4 (neg2 b61) b18 b10 (neg2 b69)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  exact u9x9 (d19620 v h) b90 b89 b576 b313 (neg2 b102) b575 b361 b39 (neg2 b93)

theorem d20814 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b58 : v 58 := u2x0 (d20813 v h) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b18 : ¬ v 18 := u2x0 (d20807 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b29 : ¬ v 29 := u9x0 (d20679 v h) (neg2 b58) (neg2 b379) (neg2 b27) b60 b576 b548 b18 (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b2 : v 2 := u2x0 (d20808 v h) (neg2 b9)
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b4 : v 4 := u9x0 (d19581 v h) (neg2 b85) b60 (neg2 b379) b8 b544 b508 b10 b507
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  exact u7x7 (d19791 v h) (neg2 b4) (neg2 b2) b217 b212 b8 b101 b7

theorem d20815 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b58 : v 58 := u2x0 (d20813 v h) (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b18 : ¬ v 18 := u2x0 (d20807 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b425 : v 425 := u4x0 (d18768 v h) b426 (neg2 b378) b8
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  exact u3x3 (d18669 v h) (neg2 b43) (neg2 b44) (neg2 b35)

theorem d20816 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b8 : v 8 := u2x0 (d20815 v h) (neg2 b9)
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b58 : v 58 := u2x0 (d20813 v h) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b18 : ¬ v 18 := u2x0 (d20807 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b29 : ¬ v 29 := u9x0 (d20679 v h) (neg2 b58) (neg2 b379) (neg2 b27) b60 b576 b548 b18 (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b21 : v 21 := u2x0 (d20792 v h) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b275 : v 275 := u6x0 (d20490 v h) b7 (neg2 b35) b5 (neg2 b58) (neg2 b61)
  have b323 : ¬ v 323 := u5x1 (d19910 v h) (neg2 b275) (neg2 b8) b508 b60
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u3x3 (d18669 v h) (neg2 b43) (neg2 b44) (neg2 b35)

theorem d20817 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected z)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b444 : v 444 := u2x0 (d20806 v h) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b18 : ¬ v 18 := u2x0 (d20807 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : v 2 := u2x0 (d20808 v h) (neg2 b9)
  have b68 : v 68 := u2x0 (d20814 v h) (neg2 b9)
  have b8 : v 8 := u2x0 (d20815 v h) (neg2 b9)
  have b5 : v 5 := u2x0 (d20816 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b136 : ¬ v 136 := u7x1 (d20688 v h) (neg2 b5) (neg2 b376) b576 b548 b18 (neg2 b9)
  have b3 : ¬ v 3 := u5x4 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b5)
  have b173 : v 173 := u4x0 (d17861 v h) b26 b136 b6
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  exact u8x8 (d19602 v h) b26 b92 b78 b34 b159 b154 (neg2 b27) (neg2 b35)

theorem d20818 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 576 ∨ v 373 ∨ v 444 ∨ ¬ v 69 ∨ v 2 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u5x5 (d10307 v h) (neg2 b376) b2 b374 b375 b373

theorem d20819 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 3 ∨ ¬ v 19 ∨ v 540 ∨ v 373 ∨ v 81 ∨ v 21 ∨ v 444 ∨ ¬ v 69 ∨ v 2 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b257 : v 257 := u5x0 (d18780 v h) b81 b21 b258 b259
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : v 249 := u5x0 (d18775 v h) b9 b247 b248 b81
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b1 : ¬ v 1 := u4x0 h.g0.c7 (neg2 b15) (neg2 b3) (neg2 b16)
  have b5 : ¬ v 5 := u4x0 h.g0.c18 (neg2 b15) (neg2 b6) (neg2 b16)
  have b323 : ¬ v 323 := u7x0 (d12609 v h) b444 b1 b5 b17 b540 (neg2 b84)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g31.c2697 (neg2 b542) (neg2 b335) b5

theorem d20820 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 58 ∨ v 2 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b19 : v 19 := u7x0 (d20818 v h) b576 b373 b444 (neg2 b69) b2 (neg2 b376)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b3 : v 3 := u5x3 (d18945 v h) b109 b107 b108 b58
  have b27 : ¬ v 27 := u8x0 (d20346 v h) (neg2 b22) (neg2 b19) b118 b119 (neg2 b3) b58 (neg2 b6)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b16 : ¬ v 16 := u11x0 (d20819 v h) (neg2 b3) (neg2 b19) b540 b373 b81 b21 b444 (neg2 b69) b2 (neg2 b376)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u4x2 (d18863 v h) b218 b217 b219
  have b10 : v 10 := u5x2 (d18782 v h) b252 b81 b254 b253
  have b20 : ¬ v 20 := u4x3 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b122 : v 122 := u5x0 (d18974 v h) b33 b124 b58 b123
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b5 : ¬ v 5 := u6x3 (d20355 v h) b94 b87 (neg2 b19) b20 (neg2 b6)
  exact u11x11 (d15135 v h) (neg2 b22) b373 (neg2 b377) (neg2 b38) b5 b612 (neg2 b102) b444 b576 b33 (neg2 b69)

theorem d20821 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 576 ∨ v 508 ∨ v 21 ∨ v 444 ∨ ¬ v 138 ∨ ¬ v 69 ∨ v 443 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x4 (d19778 v h) (neg2 b84) b304 b351 b303 b508 b9 b507 b352
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b347 : ¬ v 347 := u9x0 (d13675 v h) b575 (neg2 b19) b21 b576 (neg2 b138) b411 (neg2 b6) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u3x3 h.g25.c2196 (neg2 b414) (neg2 b359) b14

theorem d20822 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 373 ∨ v 87 ∨ ¬ v 3 ∨ v 94 ∨ ¬ v 19 ∨ v 508 ∨ v 21 ∨ v 444 ∨ ¬ v 6 ∨ v 2 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b8 : v 8 := u6x1 (d20394 v h) b87 b94 (neg2 b19) b20 (neg2 b6)
  have b5 : ¬ v 5 := u6x3 (d20355 v h) b94 b87 (neg2 b19) b20 (neg2 b6)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b375 : ¬ v 375 := u7x0 (d15166 v h) b35 b5 b443 b508 b444 b33
  have b374 : ¬ v 374 := u7x0 (d15167 v h) b5 b21 b443 b508 b444 b33
  exact u5x5 (d10307 v h) (neg2 b376) b2 b374 b375 b373

theorem d20823 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 21 ∨ v 444 ∨ v 58 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : ¬ v 508 := u7x0 (d20820 v h) b21 b444 b58 b2 (neg2 b376) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b3 : v 3 := u5x3 (d18945 v h) b109 b107 b108 b58
  have b27 : ¬ v 27 := u8x0 (d20346 v h) (neg2 b22) (neg2 b19) b118 b119 (neg2 b3) b58 (neg2 b6)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b10 : v 10 := u9x0 (d20821 v h) b576 b508 b21 b444 (neg2 b138) (neg2 b69) b443 b60
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b20 : v 20 := u12x0 (d20822 v h) b373 b87 (neg2 b3) b94 (neg2 b19) b508 b21 b444 (neg2 b6) b2 (neg2 b376)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b33 : v 33 := u6x1 (d20000 v h) b98 (neg2 b20) b58 b123 (neg2 b69)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d20824 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 10 ∨ ¬ v 33 ∨ v 34 ∨ ¬ v 576 ∨ ¬ v 379 ∨ v 508 ∨ ¬ v 29 ∨ v 507 ∨ ¬ v 22 ∨ v 119 ∨ v 118 ∨ ¬ v 102 ∨ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b25 : ¬ v 25 := u4x0 h.g5.c426 (neg2 b31) (neg2 b33) (neg2 b39)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b117 : v 117 := u5x0 (d18940 v h) b25 b118 b119 b58
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b24 : v 24 := u3x2 h.g35.c3064 (neg2 b576) (neg2 b66)
  exact u4x4 h.g4.c335 (neg2 b22) (neg2 b24) (neg2 b30) (neg2 b32)

theorem d20825 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 33 ∨ v 34 ∨ ¬ v 576 ∨ v 508 ∨ v 303 ∨ v 351 ∨ v 304 ∨ v 352 ∨ ¬ v 29 ∨ v 507 ∨ ¬ v 22 ∨ v 119 ∨ v 118 ∨ ¬ v 102 ∨ ¬ v 84 ∨ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b63 : ¬ v 63 := u9x4 (d19778 v h) (neg2 b84) b304 b351 b303 b508 b9 b507 b352
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b39 : ¬ v 39 := u15x0 (d20824 v h) b10 (neg2 b33) b34 (neg2 b576) (neg2 b379) b508 (neg2 b29) b507 (neg2 b22) b119 b118 (neg2 b102) b58 b60
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b78 : v 78 := u5x0 (d18849 v h) b157 b158 b34 b159
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b347 : ¬ v 347 := u6x0 (d18915 v h) b352 (neg2 b84) b349 b9 b351
  have b299 : ¬ v 299 := u6x0 (d18920 v h) b304 b9 b303 b301 (neg2 b84)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20826 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 27 ∨ ¬ v 10 ∨ ¬ v 33 ∨ v 79 ∨ v 508 ∨ v 444 ∨ v 119 ∨ v 109 ∨ v 118 ∨ ¬ v 102 ∨ v 218 ∨ v 108 ∨ ¬ v 69 ∨ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b25 : ¬ v 25 := u8x0 (d19103 v h) b35 b189 (neg2 b33) b194 b27 b86 b79
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b117 : v 117 := u5x0 (d18940 v h) b25 b118 b119 b58
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b3 : v 3 := u5x3 (d18945 v h) b109 b107 b108 b58
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d20827 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 444 ∨ v 58 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b508 : ¬ v 508 := u7x0 (d20820 v h) b21 b444 b58 b2 (neg2 b376) (neg2 b18)
  have b576 : v 576 := u7x0 (d20823 v h) b21 b444 b58 b2 b60 (neg2 b18)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b33 : v 33 := u6x1 (d20000 v h) b98 (neg2 b20) b58 b123 (neg2 b69)
  have b10 : v 10 := u18x0 (d20825 v h) (neg2 b33) b34 (neg2 b576) b508 b303 b351 b304 b352 (neg2 b29) b507 (neg2 b22) b119 b118 (neg2 b102) (neg2 b84) b58 b60
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b35 : v 35 := u16x0 (d20826 v h) b27 (neg2 b10) (neg2 b33) b79 b508 b444 b119 b109 b118 (neg2 b102) b218 b108 (neg2 b69) b58 b443
  have b37 : ¬ v 37 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b35)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b107 : v 107 := u5x1 (d18945 v h) b109 b108 b3 b58
  have b612 : v 612 := u10x0 (d14382 v h) b37 b508 b21 (neg2 b102) b34 b507 (neg2 b138) b411 b60
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b25 : ¬ v 25 := u4x0 h.g5.c426 (neg2 b31) (neg2 b33) (neg2 b39)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  exact u5x5 (d18940 v h) b117 b25 b118 b119 b58

theorem d20828 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 508 ∨ ¬ v 21 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 58 ∨ v 539 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b10 : ¬ v 10 := u4x1 h.g2.c183 (neg2 b6) (neg2 b19) (neg2 b21)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b3 : v 3 := u5x3 (d18945 v h) b109 b107 b108 b58
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b78 : ¬ v 78 := u8x0 (d20262 v h) b4 b411 b26 b333 b2 (neg2 b101) (neg2 b69)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b143 : v 143 := u5x2 (d18937 v h) b2 b78 b142 b144
  have b153 : v 153 := u5x4 (d18841 v h) b26 b78 b154 b152
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b13) (neg2 b25) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b25) (neg2 b31)
  have b59 : v 59 := u7x3 (d14106 v h) b1 b2 b540 b411 b539 (neg2 b69)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b20 : v 20 := u6x5 (d18547 v h) b24 b32 (neg2 b79) (neg2 b93) (neg2 b102)
  have b85 : ¬ v 85 := u8x6 (d18036 v h) b39 b23 (neg2 b79) b14 (neg2 b102) (neg2 b93) b575
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  exact u5x5 (d18849 v h) b78 b157 b158 b34 b159

theorem d20829 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 21 ∨ v 444 ∨ v 58 ∨ v 2 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b19 : ¬ v 19 := u9x0 (d20828 v h) (neg2 b508) (neg2 b21) (neg2 b101) (neg2 b29) b58 b539 b2 (neg2 b18)
  have b576 : v 576 := u7x1 (d20818 v h) b19 b373 b444 (neg2 b69) b2 (neg2 b376)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b33 : v 33 := u6x1 (d20000 v h) b98 (neg2 b20) b58 b123 (neg2 b69)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d20830 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 79 ∨ v 27 ∨ v 608 ∨ v 340 ∨ v 292 ∨ v 607 ∨ v 30 ∨ ¬ v 101 ∨ v 444 ∨ v 291 ∨ v 339 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b287 : ¬ v 287 := u10x0 (d20461 v h) b30 b608 b292 (neg2 b101) b291 b289 b27 b559 b607
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b90 : v 90 := u5x1 (d18818 v h) (neg2 b335) b339 b340 b337
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b305 : v 305 := u4x0 (d10175 v h) (neg2 b90) b564 b563
  exact u6x6 (d10267 v h) b30 (neg2 b305) b610 b608 (neg2 b101) b607

theorem d20831 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 33 ∨ v 35 ∨ v 20 ∨ v 607 ∨ v 30 ∨ ¬ v 25 ∨ ¬ v 101 ∨ v 444 ∨ ¬ v 22 ∨ v 109 ∨ ¬ v 102 ∨ v 218 ∨ v 108 ∨ v 291 ∨ v 339 ∨ ¬ v 6 ∨ ¬ v 93 ∨ v 86 ∨ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b28 : ¬ v 28 := u3x0 (d18724 v h) (neg2 b25) (neg2 b33)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b79 : v 79 := u8x7 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86
  have b19 : v 19 := u13x0 (d20830 v h) (neg2 b79) b27 b608 b340 b292 b607 b30 (neg2 b101) b444 b291 b339 b443
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b3 : v 3 := u5x3 (d18945 v h) b109 b107 b108 b58
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  exact u6x6 (d18547 v h) b24 b32 (neg2 b79) (neg2 b93) (neg2 b102) b20

theorem d20832 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 35 ∨ v 10 ∨ v 576 ∨ v 444 ∨ v 58 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u6x0 (d20827 v h) b444 b58 b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u7x0 (d20829 v h) (neg2 b21) b444 b58 b2 (neg2 b376) (neg2 b18)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b63 : ¬ v 63 := u9x4 (d19778 v h) (neg2 b84) b304 b351 b303 b508 b9 b507 b352
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b571 : ¬ v 571 := u3x0 h.g34.c3012 (neg2 b379) b10
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b107 : v 107 := u5x1 (d18945 v h) b109 b108 b3 b58
  have b373 : v 373 := u7x2 (d20818 v h) b19 b576 b444 (neg2 b69) b2 (neg2 b376)
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b4 : ¬ v 4 := u4x0 h.g2.c179 (neg2 b12) (neg2 b18) (neg2 b22)
  have b572 : ¬ v 572 := u3x0 h.g34.c3017 (neg2 b59) b3
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b445 : v 445 := u9x5 (d12027 v h) (neg2 b299) b3 b571 b443 b444 b137 b10 (neg2 b59)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d20833 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 10 ∨ v 444 ∨ v 58 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u6x0 (d20827 v h) b444 b58 b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u7x0 (d20829 v h) (neg2 b21) b444 b58 b2 (neg2 b376) (neg2 b18)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b63 : ¬ v 63 := u9x4 (d19778 v h) (neg2 b84) b304 b351 b303 b508 b9 b507 b352
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b373 : v 373 := u7x6 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b33
  have b122 : v 122 := u5x0 (d18974 v h) b33 b124 b58 b123
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b34 : ¬ v 34 := u4x2 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b38)
  have b37 : ¬ v 37 := u4x2 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b38)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d20834 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 10 ∨ v 20 ∨ v 576 ∨ v 444 ∨ v 58 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b33 : v 33 := u7x0 (d20833 v h) b10 b444 b58 b2 b60 (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b21 : v 21 := u6x0 (d20827 v h) b444 b58 b2 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b27 : ¬ v 27 := u9x0 (d20832 v h) b35 b10 b576 b444 b58 b2 b60 (neg2 b18)
  exact u21x21 (d20831 v h) b27 (neg2 b33) b35 b20 b607 b30 (neg2 b25) (neg2 b101) b444 (neg2 b22) b109 (neg2 b102) b218 b108 b291 b339 (neg2 b6) (neg2 b93) b86 b58 b443

theorem d20835 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 20 ∨ v 576 ∨ v 444 ∨ v 58 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u6x0 (d20827 v h) b444 b58 b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u7x0 (d20829 v h) (neg2 b21) b444 b58 b2 (neg2 b376) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b63 : ¬ v 63 := u9x4 (d19778 v h) (neg2 b84) b304 b351 b303 b508 b9 b507 b352
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b571 : ¬ v 571 := u3x0 h.g34.c3012 (neg2 b379) b10
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b33 : v 33 := u7x0 (d20833 v h) b10 b444 b58 b2 b60 (neg2 b18)
  have b35 : v 35 := u9x0 (d20834 v h) b10 b20 b576 b444 b58 b2 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b107 : v 107 := u5x1 (d18945 v h) b109 b108 b3 b58
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b19 : ¬ v 19 := u4x2 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b22)
  have b4 : ¬ v 4 := u4x0 h.g2.c179 (neg2 b12) (neg2 b18) (neg2 b22)
  have b373 : v 373 := u7x2 (d20818 v h) b19 b576 b444 (neg2 b69) b2 (neg2 b376)
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b445 : v 445 := u9x5 (d12027 v h) (neg2 b299) b3 b571 b443 b444 b137 b10 (neg2 b59)
  have b414 : v 414 := u4x2 (d10474 v h) (neg2 b59) b3 b413
  exact u3x3 (d10449 v h) (neg2 b414) (neg2 b138) (neg2 b445)

theorem d20836 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 25 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 22 ∨ v 109 ∨ v 108 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b3 : ¬ v 3 := u4x0 h.g2.c200 (neg2 b10) (neg2 b25) (neg2 b29)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  exact u5x5 (d18945 v h) b109 b107 b108 b3 b58

theorem d20838 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 351 ∨ v 303 ∨ v 10 ∨ v 508 ∨ v 304 ∨ v 352 ∨ v 507 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b347 : ¬ v 347 := u6x0 (d18915 v h) b352 (neg2 b84) b349 b9 b351
  have b299 : ¬ v 299 := u6x0 (d18920 v h) b304 b9 b303 b301 (neg2 b84)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20839 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 58 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b21 : v 21 := u6x0 (d20827 v h) b444 b58 b2 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b508 : ¬ v 508 := u7x0 (d20829 v h) (neg2 b21) b444 b58 b2 (neg2 b376) (neg2 b18)
  have b10 : ¬ v 10 := u8x0 (d20836 v h) (neg2 b25) (neg2 b21) (neg2 b29) (neg2 b22) b109 b108 b58
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b33 : v 33 := u7x0 (d20833 v h) b10 b444 b58 b2 b60 (neg2 b18)
  have b63 : ¬ v 63 := u9x4 (d19778 v h) (neg2 b84) b304 b351 b303 b508 b9 b507 b352
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b78 : ¬ v 78 := u9x0 (d20838 v h) b351 b303 b10 b508 b304 b352 b507 (neg2 b84)
  have b143 : v 143 := u5x2 (d18937 v h) b2 b78 b142 b144
  have b153 : v 153 := u5x4 (d18841 v h) b26 b78 b154 b152
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b13) (neg2 b25) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33)
  have b59 : v 59 := u7x3 (d14106 v h) b1 b2 b540 b411 b539 (neg2 b69)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b20 : v 20 := u8x1 (d20835 v h) b10 b576 b444 b58 b2 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d20840 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b444 : v 444 := u5x0 (d20839 v h) b58 b2 b60 (neg2 b18)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b33 : v 33 := u6x1 (d20000 v h) b98 (neg2 b20) b58 b123 (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b281 : ¬ v 281 := u6x0 (d18859 v h) b2 (neg2 b84) b285 b286 b283
  have b329 : ¬ v 329 := u6x1 (d18824 v h) b2 (neg2 b84) b333 b334 b331
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b21 : ¬ v 21 := u7x1 (d19573 v h) b98 b118 b25 (neg2 b29) b58 (neg2 b69)
  have b379 : ¬ v 379 := u5x1 (d9912 v h) b60 b10 b430 b429
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  exact u2x2 h.g29.c2527 b379 b63

theorem d20841 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 25 ∨ ¬ v 69 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b26 : v 26 := u6x1 (d20232 v h) (neg2 b69) b2 (neg2 b58) b444 (neg2 b6)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b508 : v 508 := u9x6 (d19841 v h) b352 b9 (neg2 b84) (neg2 b58) b304 b351 b507 b303
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b5 : v 5 := u9x7 (d19771 v h) b339 (neg2 b84) (neg2 b58) b444 (neg2 b101) b291 b443 b27
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b540 : ¬ v 540 := u2x0 h.g31.c2678 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b3 : v 3 := u10x5 (d20108 v h) (neg2 b138) b60 b17 b576 b572 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b16 : ¬ v 16 := u11x0 (d20819 v h) (neg2 b3) (neg2 b19) b540 b373 b81 b21 b444 (neg2 b69) b2 (neg2 b376)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b59 : v 59 := u7x3 (d14106 v h) b1 b2 b540 b411 b539 (neg2 b69)
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  exact u9x9 (d20088 v h) b34 (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411

theorem d20842 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 5 ∨ v 4 ∨ v 576 ∨ ¬ v 508 ∨ ¬ v 26 ∨ ¬ v 6 ∨ ¬ v 92 ∨ ¬ v 93 ∨ v 17 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b572 : v 572 := u6x3 (d20094 v h) (neg2 b92) b4 b60 b3 (neg2 b58)
  have b65 : v 65 := u2x1 h.g34.c3015 (neg2 b572)
  have b8 : v 8 := u2x1 (d18697 v h) (neg2 b572)
  have b59 : ¬ v 59 := u3x1 h.g34.c3017 (neg2 b572) b3
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b14 : ¬ v 14 := u3x1 (d18678 v h) (neg2 b39) (neg2 b8)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b578 : v 578 := u10x0 (d12059 v h) b14 b7 b576 b3 (neg2 b65) b17 b59 (neg2 b378) (neg2 b93)
  exact u6x6 (d17660 v h) (neg2 b578) b23 b17 b444 (neg2 b58) b443

theorem d20843 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b26 : v 26 := u6x1 (d20232 v h) (neg2 b69) b2 (neg2 b58) b444 (neg2 b6)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b508 : v 508 := u9x6 (d19841 v h) b352 b9 (neg2 b84) (neg2 b58) b304 b351 b507 b303
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b5 : v 5 := u9x7 (d19771 v h) b339 (neg2 b84) (neg2 b58) b444 (neg2 b101) b291 b443 b27
  have b3 : v 3 := u14x0 (d20842 v h) (neg2 b5) b4 b576 (neg2 b508) (neg2 b26) (neg2 b6) (neg2 b92) (neg2 b93) b17 b444 b2 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b25 : v 25 := u7x1 (d19757 v h) b1 (neg2 b101) (neg2 b58) b327 (neg2 b84) b279
  have b10 : v 10 := u8x0 (d20841 v h) (neg2 b25) (neg2 b69) b21 b444 b2 b60 (neg2 b18)
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d20844 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 35 ∨ ¬ v 3 ∨ ¬ v 138 ∨ ¬ v 33 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 508 ∨ v 576 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b34 : v 34 := u16x4 (d19533 v h) b576 b35 b4 b19 (neg2 b138) (neg2 b3) b8 b571 b575 b444 b411 (neg2 b93) (neg2 b102) (neg2 b17) b612
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d20845 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 94 ∨ v 27 ∨ v 291 ∨ v 339 ∨ ¬ v 138 ∨ ¬ v 33 ∨ ¬ v 93 ∨ v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b19 : v 19 := u13x0 (d20844 v h) b35 (neg2 b3) (neg2 b138) (neg2 b33) (neg2 b93) (neg2 b102) (neg2 b508) b576 b21 b444 (neg2 b58) (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b87 : v 87 := u6x0 (d20394 v h) b8 b94 (neg2 b19) b20 (neg2 b6)
  have b88 : v 88 := u16x0 (d20270 v h) b35 (neg2 b19) b253 b291 b339 b81 b20 b27 (neg2 b101) (neg2 b93) b443 b21 b444 (neg2 b6) b10
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d20846 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 285 ∨ ¬ v 138 ∨ ¬ v 33 ∨ v 258 ∨ v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : v 4 := u6x1 (d20094 v h) (neg2 b92) b60 b572 b3 (neg2 b58)
  have b17 : v 17 := u10x2 (d20108 v h) (neg2 b138) b60 b576 b572 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b85 : v 85 := u7x5 (d19226 v h) (neg2 b25) (neg2 b33) b78 b159 b154 (neg2 b17)
  have b88 : ¬ v 88 := u9x4 (d18432 v h) (neg2 b101) b283 b331 b34 b333 b285 b26 b411
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18) (neg2 b24)

theorem d20847 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 33 ∨ ¬ v 173 ∨ v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b3 : v 3 := u16x0 (d20846 v h) b285 (neg2 b138) (neg2 b33) b258 b208 (neg2 b25) (neg2 b6) (neg2 b508) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b94 : v 94 := u21x1 (d20845 v h) (neg2 b3) b27 b291 b339 (neg2 b138) (neg2 b33) (neg2 b93) b208 (neg2 b25) (neg2 b6) (neg2 b508) b20 b576 b10 (neg2 b68) b21 b444 (neg2 b58) b443 (neg2 b18)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d20848 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 16 ∨ v 35 ∨ v 27 ∨ ¬ v 33 ∨ ¬ v 93 ∨ v 194 ∨ v 189 ∨ ¬ v 25 ∨ ¬ v 6 ∨ v 20 ∨ v 576 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b19 : v 19 := u6x1 (d18236 v h) b17 (neg2 b93) b576 (neg2 b58) b444
  have b86 : v 86 := u8x6 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b79
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  exact u4x4 (d18864 v h) b224 b223 b222 b20

theorem d20849 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 137 ∨ ¬ v 33 ∨ ¬ v 173 ∨ v 194 ∨ v 189 ∨ ¬ v 102 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b17 : v 17 := u15x0 (d20848 v h) (neg2 b16) b35 b27 (neg2 b33) (neg2 b93) b194 b189 (neg2 b25) (neg2 b6) b20 b576 (neg2 b68) b444 (neg2 b58)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  exact u14x14 (d20160 v h) b34 (neg2 b137) (neg2 b173) (neg2 b85) (neg2 b102) b258 b4 (neg2 b17) (neg2 b508) (neg2 b3) b21 (neg2 b58) (neg2 b6) b10

theorem d20850 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 12 ∨ v 3 ∨ ¬ v 85 ∨ ¬ v 93 ∨ ¬ v 6 ∨ v 544 ∨ v 576 ∨ v 444 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : v 19 := u6x1 (d18236 v h) b17 (neg2 b93) b576 (neg2 b58) b444
  have b22 : v 22 := u7x1 (d20149 v h) b544 b17 (neg2 b85) b3 (neg2 b58) b444
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d20851 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 24 ∨ v 26 ∨ v 3 ∨ ¬ v 85 ∨ ¬ v 101 ∨ ¬ v 508 ∨ v 10 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : v 4 := u13x1 (d18527 v h) b26 (neg2 b16) b608 (neg2 b63) (neg2 b85) b3 b544 (neg2 b68) b543 b411 (neg2 b101) b10
  exact u4x4 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18) (neg2 b24)

theorem d20852 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 173 ∨ v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u15x0 (d20847 v h) (neg2 b33) (neg2 b173) b208 (neg2 b25) (neg2 b6) (neg2 b508) b20 b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : ¬ v 3 := u18x0 (d20849 v h) (neg2 b137) (neg2 b33) (neg2 b173) b194 b189 (neg2 b102) (neg2 b25) (neg2 b6) (neg2 b508) b20 b576 b10 (neg2 b68) b21 b444 (neg2 b58) (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b17 : v 17 := u10x0 (d20850 v h) (neg2 b12) b3 (neg2 b85) (neg2 b93) (neg2 b6) b544 b576 b444 (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u11x0 (d20851 v h) (neg2 b24) b26 b3 (neg2 b85) (neg2 b101) (neg2 b508) b10 (neg2 b68) (neg2 b58) (neg2 b18)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  exact u11x11 (d18443 v h) b34 b3 b158 (neg2 b35) b544 (neg2 b508) b159 (neg2 b85) b78 (neg2 b58) (neg2 b6)

theorem d20853 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 325 ∨ v 277 ∨ v 327 ∨ v 279 ∨ v 328 ∨ v 280 ∨ v 33 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b275 : ¬ v 275 := u6x0 (d18944 v h) (neg2 b88) b279 b280 b277 b33
  have b323 : ¬ v 323 := u6x1 (d18813 v h) b325 b327 b33 b328 (neg2 b88)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d20854 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 138 ∨ v 27 ∨ ¬ v 3 ∨ v 328 ∨ v 280 ∨ v 33 ∨ ¬ v 93 ∨ v 208 ∨ ¬ v 6 ∨ v 81 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b19 : v 19 := u6x1 (d18236 v h) b17 (neg2 b93) b576 (neg2 b58) b444
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b5 : v 5 := u12x8 (d18465 v h) (neg2 b138) b81 b208 b27 b20 (neg2 b58) b444 (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b88 : ¬ v 88 := u9x0 (d20853 v h) b325 b277 b327 b279 b328 b280 b33 (neg2 b58)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d20855 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 334 ∨ v 286 ∨ v 26 ∨ v 333 ∨ v 285 ∨ v 331 ∨ v 283 ∨ v 411 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b281 : ¬ v 281 := u6x0 (d18858 v h) (neg2 b87) b285 b283 b26 b286
  have b329 : ¬ v 329 := u6x2 (d18823 v h) (neg2 b87) b26 b334 b331 b333
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d20856 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 79 ∨ ¬ v 34 ∨ v 30 ∨ ¬ v 88 ∨ v 27 ∨ ¬ v 173 ∨ v 194 ∨ ¬ v 101 ∨ v 608 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b335 : ¬ v 335 := u10x0 (d12129 v h) b608 b556 b607 b35 b555 (neg2 b88) b30 b27 (neg2 b101)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b469 : v 469 := u5x4 (d9944 v h) b61 (neg2 b381) b23 b470
  have b47 : ¬ v 47 := u7x3 (d10702 v h) b20 b458 (neg2 b173) (neg2 b39) (neg2 b378) b61
  exact u2x2 h.g27.c2385 (neg2 b469) b47

theorem d20857 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 3 ∨ ¬ v 173 ∨ v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b33 : ¬ v 33 := u14x0 (d20852 v h) (neg2 b173) b208 (neg2 b25) (neg2 b6) (neg2 b508) b20 b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b17 : v 17 := u18x0 (d20854 v h) (neg2 b138) b27 (neg2 b3) b328 b280 b33 (neg2 b93) b208 (neg2 b6) b81 b20 b576 b10 b21 b444 (neg2 b58) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b87 : ¬ v 87 := u10x0 (d20855 v h) b334 b286 b26 b333 b285 b331 b283 b411 b60
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b8 : v 8 := u6x1 (d19530 v h) b94 (neg2 b3) b20 b87 (neg2 b17)
  have b252 : v 252 := u10x5 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b253 b217 b20 (neg2 b68) b10
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b30 : ¬ v 30 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b25)
  have b34 : v 34 := u9x0 (d20088 v h) (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411
  have b79 : ¬ v 79 := u13x1 (d20830 v h) b19 b27 b608 b340 b292 b607 b30 (neg2 b101) b444 b291 b339 b443
  have b35 : v 35 := u13x0 (d20856 v h) b79 (neg2 b34) b30 (neg2 b88) b27 (neg2 b173) b194 (neg2 b101) b608 b20 (neg2 b58) (neg2 b18)
  exact u3x3 (d18657 v h) (neg2 b35) (neg2 b8) (neg2 b6)

theorem d20858 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 19 ∨ v 79 ∨ ¬ v 137 ∨ v 27 ∨ ¬ v 173 ∨ v 194 ∨ ¬ v 101 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b257 : v 257 := u5x0 (d18780 v h) b81 b21 b258 b259
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  exact u13x13 (d20856 v h) b35 b79 (neg2 b34) b30 (neg2 b88) b27 (neg2 b173) b194 (neg2 b101) b608 b20 (neg2 b58) (neg2 b18)

theorem d20859 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 137 ∨ v 27 ∨ ¬ v 173 ∨ v 194 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b19 : v 19 := u6x1 (d18236 v h) b17 (neg2 b93) b576 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b35 : v 35 := u15x0 (d20858 v h) (neg2 b19) b79 (neg2 b137) b27 (neg2 b173) b194 (neg2 b101) (neg2 b6) (neg2 b508) b20 b10 b21 (neg2 b58) (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d20860 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 173 ∨ v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b138 : ¬ v 138 := u15x0 (d20857 v h) (neg2 b3) (neg2 b173) b208 (neg2 b25) (neg2 b6) (neg2 b508) b20 b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : v 17 := u17x0 (d20859 v h) (neg2 b137) b27 (neg2 b173) b194 (neg2 b102) (neg2 b101) (neg2 b6) (neg2 b508) b20 b576 b10 (neg2 b68) b21 b444 (neg2 b58) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b8 : v 8 := u12x1 (d18565 v h) b2 b4 (neg2 b3) (neg2 b85) b26 (neg2 b17) b411 (neg2 b58) b138 (neg2 b101) b20
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b253 : v 253 := u10x4 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b252 b217 b20 (neg2 b68) b10
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  exact u2x2 h.g14.c1216 (neg2 b253) b95

theorem d20861 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 3 ∨ ¬ v 173 ∨ v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b17 : v 17 := u10x2 (d20108 v h) (neg2 b138) b60 b576 b572 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b4 : v 4 := u6x1 (d20094 v h) (neg2 b92) b60 b572 b3 (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b87 : ¬ v 87 := u10x0 (d20855 v h) b334 b286 b26 b333 b285 b331 b283 b411 b60
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c181 (neg2 b4) (neg2 b18) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u4x2 (d18863 v h) b218 b217 b219
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b34 : ¬ v 34 := u3x1 (d18685 v h) (neg2 b4) (neg2 b8)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  exact u9x9 (d20088 v h) b34 (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411

theorem d20862 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b3 : ¬ v 3 := u14x0 (d20860 v h) (neg2 b173) b208 (neg2 b25) (neg2 b6) (neg2 b508) b20 b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u14x0 (d20861 v h) b3 (neg2 b173) b208 (neg2 b25) (neg2 b6) (neg2 b508) b20 b576 b10 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b17 : v 17 := u10x0 (d20850 v h) (neg2 b12) b3 (neg2 b85) (neg2 b93) (neg2 b6) b544 b576 b444 (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b27 : ¬ v 27 := u14x9 (d18562 v h) b3 b222 (neg2 b85) b26 (neg2 b508) b543 b411 (neg2 b68) (neg2 b101) b20 (neg2 b18) (neg2 b6) b10
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b16 : ¬ v 16 := u11x0 (d20851 v h) (neg2 b24) b26 b3 (neg2 b85) (neg2 b101) (neg2 b508) b10 (neg2 b68) (neg2 b58) (neg2 b18)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u4x2 (d18863 v h) b218 b217 b219
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d20863 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 19 ∨ ¬ v 3 ∨ v 252 ∨ v 222 ∨ ¬ v 101 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b31 : ¬ v 31 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b25)
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  exact u10x10 (d18055 v h) b23 b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443

theorem d20864 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 30 ∨ v 193 ∨ v 79 ∨ ¬ v 3 ∨ v 194 ∨ ¬ v 25 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d20865 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 35 ∨ ¬ v 19 ∨ v 87 ∨ v 222 ∨ ¬ v 137 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 81 ∨ v 20 ∨ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b5 : ¬ v 5 := u6x3 (d20355 v h) b94 b87 (neg2 b19) b20 (neg2 b6)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b95 : ¬ v 95 := u10x0 (d18466 v h) b35 (neg2 b137) (neg2 b102) b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  exact u5x5 (d18782 v h) b252 b81 b10 b254 b253

theorem d20866 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 30 ∨ v 17 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 59 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b94 : v 94 := u15x0 (d20865 v h) b35 (neg2 b19) b87 b222 (neg2 b137) (neg2 b102) (neg2 b6) b81 b20 b10 b444 (neg2 b58) b443 (neg2 b18)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b22 : ¬ v 22 := u4x1 h.g3.c319 (neg2 b18) (neg2 b26) (neg2 b30)
  have b5 : v 5 := u15x8 (d20444 v h) (neg2 b508) b22 b340 b339 (neg2 b172) b21 b17 b35 b59 (neg2 b3) (neg2 b58) b444 b443 (neg2 b6)
  have b24 : ¬ v 24 := u15x0 (d20171 v h) (neg2 b102) (neg2 b19) (neg2 b86) b17 b59 (neg2 b85) b548 b612 b2 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  exact u10x10 (d18110 v h) b13 b580 b364 b316 (neg2 b19) (neg2 b94) (neg2 b85) (neg2 b86) (neg2 b6) (neg2 b58)

theorem d20867 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 3 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 59 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b93 : ¬ v 93 := u15x0 (d20863 v h) (neg2 b19) (neg2 b3) b252 b222 (neg2 b101) (neg2 b25) (neg2 b6) (neg2 b508) b20 b576 b10 b444 (neg2 b58) b443
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b35 : v 35 := u19x0 (d20866 v h) (neg2 b30) b17 b27 (neg2 b3) (neg2 b137) (neg2 b172) (neg2 b102) (neg2 b101) (neg2 b6) (neg2 b508) b20 b10 b59 b21 b444 (neg2 b58) b2 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b94 : v 94 := u6x2 (d20394 v h) b87 b8 (neg2 b19) b20 (neg2 b6)
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b582 : v 582 := u9x0 (d17915 v h) b580 b24 b32 (neg2 b101) b27 (neg2 b94) b444 (neg2 b58)
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  exact u8x8 (d17079 v h) b61 b21 (neg2 b29) (neg2 b25) b462 b450 (neg2 b379) b17

theorem d20868 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 59 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u20x0 (d20867 v h) (neg2 b3) (neg2 b137) (neg2 b172) (neg2 b102) (neg2 b101) (neg2 b25) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b59 (neg2 b68) b21 b444 (neg2 b58) b2 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b94 : ¬ v 94 := u8x2 (d18108 v h) b26 b4 (neg2 b101) (neg2 b85) b331 b283 b411
  have b253 : v 253 := u10x4 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b252 b217 b20 (neg2 b68) b10
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b25)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b311 : ¬ v 311 := u8x0 (d17896 v h) b31 b23 b608 (neg2 b101) b27 b444 (neg2 b58)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b586 : v 586 := u5x1 (d10215 v h) b311 (neg2 b95) b584 b583
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b445 : v 445 := u5x2 (d10348 v h) b23 (neg2 b359) b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2782 (neg2 b359) b23
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547 b550

theorem d20869 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 12 ∨ v 3 ∨ ¬ v 85 ∨ ¬ v 6 ∨ v 544 ∨ v 20 ∨ v 444 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b22 : v 22 := u7x1 (d20149 v h) b544 b17 (neg2 b85) b3 (neg2 b58) b444
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d20870 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 26 ∨ v 289 ∨ v 337 ∨ v 3 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b27 : ¬ v 27 := u14x9 (d18562 v h) b3 b222 (neg2 b85) b26 (neg2 b508) b543 b411 (neg2 b68) (neg2 b101) b20 (neg2 b18) (neg2 b6) b10
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b94 : ¬ v 94 := u10x4 (d18759 v h) b292 b340 b443 b337 b27 b19 b444 (neg2 b86) b289
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u11x0 (d20851 v h) (neg2 b24) b26 b3 (neg2 b85) (neg2 b101) (neg2 b508) b10 (neg2 b68) (neg2 b58) (neg2 b18)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u4x2 (d18863 v h) b218 b217 b219
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  exact u9x9 (d18265 v h) b35 (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444

theorem d20871 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b173 : ¬ v 173 := u13x0 (d20862 v h) b208 (neg2 b25) (neg2 b6) (neg2 b508) b20 b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b3 : ¬ v 3 := u19x0 (d20868 v h) (neg2 b137) (neg2 b172) (neg2 b102) (neg2 b101) (neg2 b25) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b59 (neg2 b68) b21 b444 (neg2 b58) b2 (neg2 b18)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b5 : ¬ v 5 := u14x11 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b17 : v 17 := u9x0 (d20869 v h) (neg2 b12) b3 (neg2 b85) (neg2 b6) b544 b20 b444 (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b19 : v 19 := u18x0 (d20870 v h) b26 b289 b337 b3 (neg2 b85) (neg2 b86) (neg2 b102) (neg2 b101) (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 (neg2 b58) b443 (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b94 : ¬ v 94 := u8x2 (d18108 v h) b26 b4 (neg2 b101) (neg2 b85) b331 b283 b411
  have b8 : v 8 := u6x1 (d20394 v h) b87 b94 (neg2 b19) b20 (neg2 b6)
  have b35 : v 35 := u15x1 (d20865 v h) b94 (neg2 b19) b87 b222 (neg2 b137) (neg2 b102) (neg2 b6) b81 b20 b10 b444 (neg2 b58) b443 (neg2 b18)
  exact u3x3 (d18657 v h) (neg2 b35) (neg2 b8) (neg2 b6)

theorem d20872 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 3 ∨ ¬ v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 59 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b102 : v 102 := u8x1 (d18436 v h) b81 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : ¬ v 101 := u19x4 (d20868 v h) (neg2 b3) (neg2 b137) (neg2 b172) (neg2 b102) (neg2 b25) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b59 (neg2 b68) b21 b444 (neg2 b58) b2 (neg2 b18)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b8 : v 8 := u6x0 (d17957 v h) b136 b218 b219 (neg2 b208) (neg2 b68)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b189 : ¬ v 189 := u2x0 h.g11.c959 b32
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b5 : v 5 := u16x11 (d18430 v h) b35 (neg2 b3) b584 (neg2 b23) (neg2 b102) (neg2 b508) b21 (neg2 b19) b173 (neg2 b58) b443 b444 (neg2 b18) (neg2 b6) b10
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b213 : v 213 := u4x0 (d18868 v h) b7 b214 b212
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d20873 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 369 ∨ v 321 ∨ v 24 ∨ ¬ v 102 ∨ ¬ v 86 ∨ v 612 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b365 : ¬ v 365 := u5x0 (d18896 v h) b369 b24 b367 (neg2 b86)
  have b317 : ¬ v 317 := u5x0 (d18919 v h) b319 b321 b24 (neg2 b86)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d20874 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 208 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 59 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u17x0 (d20872 v h) (neg2 b3) (neg2 b208) (neg2 b25) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b59 (neg2 b68) b21 b444 (neg2 b58) b2 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b102 : v 102 := u8x0 (d20165 v h) b252 b257 (neg2 b17) b81 (neg2 b3) b21 b10
  have b8 : v 8 := u11x1 (d20350 v h) (neg2 b85) b331 b283 (neg2 b3) b222 b26 (neg2 b17) b4 b20 b411
  have b101 : ¬ v 101 := u8x3 (d18108 v h) b26 b4 (neg2 b94) (neg2 b85) b331 b283 b411
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b15 : v 15 := u8x0 (d20873 v h) b369 b321 b24 (neg2 b102) (neg2 b86) b612 (neg2 b58)
  have b5 : ¬ v 5 := u4x0 h.g0.c18 (neg2 b15) (neg2 b6) (neg2 b16)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u10x10 (d18759 v h) b292 b340 b443 b337 (neg2 b94) b27 b19 b444 (neg2 b86) b289

theorem d20875 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 26 ∨ v 289 ∨ v 337 ∨ v 3 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ ¬ v 68 ∨ v 444 ∨ v 331 ∨ v 283 ∨ v 543 ∨ v 411 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b4 : v 4 := u8x1 (d18108 v h) b26 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b27 : ¬ v 27 := u14x9 (d18562 v h) b3 b222 (neg2 b85) b26 (neg2 b508) b543 b411 (neg2 b68) (neg2 b101) b20 (neg2 b18) (neg2 b6) b10
  have b19 : ¬ v 19 := u4x3 h.g2.c176 (neg2 b4) (neg2 b6) (neg2 b18)
  exact u9x9 (d19105 v h) (neg2 b86) (neg2 b101) b27 (neg2 b94) b337 b443 b444 b289 b19

theorem d20876 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 102 ∨ ¬ v 23 ∨ v 219 ∨ ¬ v 17 ∨ ¬ v 11 ∨ v 5 ∨ v 3 ∨ ¬ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 10 ∨ v 69 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b19 : ¬ v 19 := u15x10 (d18472 v h) (neg2 b102) (neg2 b508) (neg2 b137) b3 (neg2 b172) b339 b291 b61 (neg2 b68) b444 b5 (neg2 b18) (neg2 b6) b10
  have b35 : v 35 := u10x5 (d18741 v h) b339 (neg2 b86) b289 b337 (neg2 b102) b443 b19 b444 b291
  have b218 : v 218 := u12x1 (d20380 v h) b27 b219 (neg2 b102) (neg2 b94) (neg2 b172) b19 b289 b337 b444 b443 (neg2 b6)
  have b34 : v 34 := u16x12 (d18605 v h) (neg2 b208) (neg2 b102) (neg2 b85) b289 b337 b78 (neg2 b58) b544 (neg2 b508) b3 b27 b443 b444 b19 (neg2 b6)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b311 : ¬ v 311 := u8x0 (d18266 v h) b33 b39 b612 b13 (neg2 b102) (neg2 b381) b59
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b445 : ¬ v 445 := u7x4 (d16146 v h) b2 (neg2 b172) b138 (neg2 b374) (neg2 b58) b60
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d20877 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 26 ∨ v 5 ∨ v 3 ∨ v 153 ∨ ¬ v 6 ∨ v 600 ∨ v 544 ∨ ¬ v 29 ∨ v 59 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b154 : v 154 := u8x1 (d18422 v h) b3 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b602 : ¬ v 602 := u3x0 h.g37.c3330 (neg2 b323) b3
  have b317 : v 317 := u5x0 (d10247 v h) b602 b600 (neg2 b99) b599
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  exact u3x3 h.g24.c2189 (neg2 b413) (neg2 b317) b16

theorem d20878 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b600 : ¬ v 600 := u3x0 h.g37.c3318 (neg2 b63) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b208 : v 208 := u13x0 (d20871 v h) (neg2 b25) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : ¬ v 3 := u16x0 (d20874 v h) (neg2 b208) (neg2 b25) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b59 (neg2 b68) b21 b444 (neg2 b58) b2 (neg2 b18)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b5 : ¬ v 5 := u14x11 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b11 : v 11 := u13x1 (d20097 v h) b2 (neg2 b85) (neg2 b172) b138 b60 b548 b544 b59 b3 (neg2 b58) b444 (neg2 b18)
  have b17 : v 17 := u9x0 (d20869 v h) (neg2 b12) b3 (neg2 b85) (neg2 b6) b544 b20 b444 (neg2 b58)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b101 : ¬ v 101 := u20x0 (d20875 v h) b26 b289 b337 b3 (neg2 b85) (neg2 b86) (neg2 b94) (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 b331 b283 b543 b411 b443 (neg2 b18)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b27 : ¬ v 27 := u13x0 (d20877 v h) b26 b5 b3 b153 (neg2 b6) b600 b544 (neg2 b29) b59 (neg2 b68) (neg2 b58) b60
  have b102 : ¬ v 102 := u17x1 (d20876 v h) b27 (neg2 b23) b219 (neg2 b17) (neg2 b11) b5 b3 (neg2 b208) (neg2 b6) (neg2 b508) b10 b69 b444 b2 b60 (neg2 b18)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b4 : ¬ v 4 := u4x0 h.g2.c180 (neg2 b14) (neg2 b18) (neg2 b23)
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  exact u4x4 h.g4.c376 (neg2 b18) (neg2 b23) (neg2 b42) (neg2 b47)

theorem d20879 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 327 ∨ v 279 ∨ v 94 ∨ ¬ v 19 ∨ ¬ v 3 ∨ ¬ v 101 ∨ v 25 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b87 : v 87 := u6x1 (d20355 v h) b94 (neg2 b19) (neg2 b5) b20 (neg2 b6)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  exact u8x8 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 b1 (neg2 b58)

theorem d20880 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 101 ∨ v 208 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 59 ∨ v 444 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b5 : ¬ v 5 := u11x0 (d20879 v h) b327 b279 b94 (neg2 b19) (neg2 b3) (neg2 b101) b25 (neg2 b6) b20 (neg2 b58)
  have b27 : v 27 := u12x3 (d18465 v h) (neg2 b138) b81 b208 b20 (neg2 b58) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b281 : ¬ v 281 := u6x0 (d10269 v h) b26 b610 b608 (neg2 b101) b607
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d20881 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 222 ∨ v 87 ∨ ¬ v 137 ∨ ¬ v 19 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 81 ∨ v 20 ∨ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b8 : v 8 := u6x1 (d20394 v h) b87 b94 (neg2 b19) b20 (neg2 b6)
  have b35 : v 35 := u15x1 (d20865 v h) b94 (neg2 b19) b87 b222 (neg2 b137) (neg2 b102) (neg2 b6) b81 b20 b10 b444 (neg2 b58) b443 (neg2 b18)
  exact u3x3 (d18657 v h) (neg2 b35) (neg2 b8) (neg2 b6)

theorem d20882 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 137 ∨ v 17 ∨ ¬ v 3 ∨ v 208 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b173 : ¬ v 173 := u17x3 (d20859 v h) b17 (neg2 b137) b27 b194 (neg2 b102) (neg2 b101) (neg2 b6) (neg2 b508) b20 b576 b10 (neg2 b68) b21 b444 (neg2 b58) (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : v 94 := u14x0 (d20881 v h) b222 b87 (neg2 b137) (neg2 b19) (neg2 b102) (neg2 b6) b81 b20 b10 b444 (neg2 b58) b443 (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b1 : v 1 := u7x0 (d18425 v h) b17 b25 (neg2 b101) (neg2 b86) (neg2 b94) (neg2 b58)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u12x12 (d18475 v h) (neg2 b101) (neg2 b137) (neg2 b172) b339 b291 b27 b289 b337 b443 b444 (neg2 b19) (neg2 b18)

theorem d20883 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 87 ∨ ¬ v 18 ∨ ¬ v 137 ∨ ¬ v 19 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 81 ∨ v 20 ∨ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b222 : v 222 := u14x1 (d20881 v h) b94 b87 (neg2 b137) (neg2 b19) (neg2 b102) (neg2 b6) b81 b20 b10 b444 (neg2 b58) b443 (neg2 b18)
  exact u2x2 h.g12.c1089 (neg2 b222) b87

theorem d20884 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 3 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b25 : ¬ v 25 := u12x0 (d20878 v h) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b138 : ¬ v 138 := u16x0 (d20880 v h) b17 (neg2 b3) (neg2 b101) b208 b25 (neg2 b6) (neg2 b508) b20 (neg2 b29) b10 b59 b444 (neg2 b58) b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b27 : v 27 := u17x0 (d20882 v h) (neg2 b137) b17 (neg2 b3) b208 b25 (neg2 b6) (neg2 b508) b20 b576 b10 (neg2 b68) b21 b444 (neg2 b58) b443 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b94 : ¬ v 94 := u8x2 (d18108 v h) b26 b4 (neg2 b101) (neg2 b85) b331 b283 b411
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  exact u13x13 (d20883 v h) b94 b87 (neg2 b18) (neg2 b137) (neg2 b19) (neg2 b102) (neg2 b6) b81 b20 b10 b444 (neg2 b58) b443

theorem d20885 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 556 ∨ v 310 ∨ v 358 ∨ v 22 ∨ ¬ v 88 ∨ ¬ v 93 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b305 : ¬ v 305 := u5x0 (d18878 v h) b310 b22 b307 (neg2 b93)
  have b353 : ¬ v 353 := u5x0 (d18879 v h) b358 b22 b355 (neg2 b93)
  have b558 : v 558 := u5x1 (d10159 v h) b305 b556 b555 (neg2 b88)
  exact u2x2 h.g33.c2858 (neg2 b558) b353

theorem d20886 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 22 ∨ ¬ v 88 ∨ ¬ v 12 ∨ ¬ v 93 ∨ v 291 ∨ v 339 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b38 : ¬ v 38 := u3x2 (d18668 v h) (neg2 b12) (neg2 b8)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b11 : v 11 := u8x0 (d20885 v h) b556 b310 b358 b22 (neg2 b88) (neg2 b93) (neg2 b58)
  have b5 : ¬ v 5 := u4x0 h.g0.c16 (neg2 b11) (neg2 b6) (neg2 b12)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u9x9 (d18751 v h) (neg2 b88) b35 b443 b444 (neg2 b102) b339 b291 b289 b337

theorem d20887 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 87 ∨ v 333 ∨ v 285 ∨ ¬ v 101 ∨ v 331 ∨ v 283 ∨ v 411 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  exact u10x10 (d20855 v h) (neg2 b87) b334 b286 b26 b333 b285 b331 b283 b411 b60

theorem d20888 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 87 ∨ v 27 ∨ v 291 ∨ v 339 ∨ v 19 ∨ ¬ v 101 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  exact u9x9 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b27 b337 (neg2 b101) b443

theorem d20889 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 27 ∨ ¬ v 138 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 208 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 69 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b85 : ¬ v 85 := u2x1 h.g14.c1214 (neg2 b252)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b34 : v 34 := u9x0 (d20088 v h) (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411
  have b143 : v 143 := u5x2 (d18214 v h) b2 b142 b144 b69
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b8 : ¬ v 8 := u13x0 (d20886 v h) b22 (neg2 b88) (neg2 b12) (neg2 b93) b291 b339 (neg2 b102) (neg2 b6) (neg2 b508) b444 (neg2 b58) b443
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b5 : v 5 := u9x6 (d18217 v h) (neg2 b138) (neg2 b87) (neg2 b58) b443 b27 (neg2 b101) b444 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b95 : ¬ v 95 := u8x5 (d17745 v h) b33 (neg2 b87) b328 b280 b25 b1 (neg2 b58)
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b31 : v 31 := u10x1 (d18055 v h) b23 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b26 : v 26 := u9x0 (d20887 v h) (neg2 b87) b333 b285 (neg2 b101) b331 b283 b411 b60
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34)
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b79 : ¬ v 79 := u9x0 (d20888 v h) (neg2 b87) b27 b291 b339 b19 (neg2 b101) b444 b443
  have b35 : v 35 := u5x1 (d18904 v h) b193 b194 b192 b79
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  exact u8x8 (d20885 v h) b11 b556 b310 b358 b22 (neg2 b88) (neg2 b93) (neg2 b58)

theorem d20890 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 138 ∨ ¬ v 3 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b17 : v 17 := u14x0 (d20884 v h) (neg2 b3) b208 (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b25 : ¬ v 25 := u12x0 (d20878 v h) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b24 : ¬ v 24 := u18x0 (d20889 v h) b27 (neg2 b138) (neg2 b17) (neg2 b3) b208 b25 (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b69 b444 b2 b60 (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b257 : v 257 := u5x0 (d18780 v h) b81 b21 b258 b259
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b5 : v 5 := u9x6 (d18217 v h) (neg2 b138) (neg2 b87) (neg2 b58) b443 b27 (neg2 b101) b444 (neg2 b18)
  have b26 : v 26 := u9x0 (d20887 v h) (neg2 b87) b333 b285 (neg2 b101) b331 b283 b411 b60
  have b79 : ¬ v 79 := u9x0 (d20888 v h) (neg2 b87) b27 b291 b339 b19 (neg2 b101) b444 b443
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b34 : v 34 := u9x0 (d20088 v h) (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411
  have b35 : v 35 := u13x0 (d20856 v h) b79 (neg2 b34) b30 (neg2 b88) b27 (neg2 b173) b194 (neg2 b101) b608 b20 (neg2 b58) (neg2 b18)
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b323 : v 323 := u10x0 (d20099 v h) b15 (neg2 b102) (neg2 b93) b2 (neg2 b26) b20 b59 (neg2 b58) (neg2 b18)
  have b317 : ¬ v 317 := u5x1 (d18856 v h) b319 b40 b321 (neg2 b88)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d20891 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 94 ∨ ¬ v 93 ∨ v 253 ∨ v 291 ∨ v 339 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b8 : v 8 := u6x1 (d19530 v h) b94 (neg2 b3) b20 b87 (neg2 b17)
  have b252 : v 252 := u10x5 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b253 b217 b20 (neg2 b68) b10
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  exact u13x13 (d20886 v h) (neg2 b8) b22 (neg2 b88) (neg2 b12) (neg2 b93) b291 b339 (neg2 b102) (neg2 b6) (neg2 b508) b444 (neg2 b58) b443

theorem d20892 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 93 ∨ v 333 ∨ v 285 ∨ v 291 ∨ v 339 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 208 ∨ ¬ v 6 ∨ v 444 ∨ v 331 ∨ v 283 ∨ ¬ v 58 ∨ v 443 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b34 : v 34 := u9x0 (d20088 v h) (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b11 : v 11 := u8x0 (d20885 v h) b556 b310 b358 b22 (neg2 b88) (neg2 b93) (neg2 b58)
  have b5 : ¬ v 5 := u4x0 h.g0.c16 (neg2 b11) (neg2 b6) (neg2 b12)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u9x9 (d18751 v h) (neg2 b88) b35 b443 b444 (neg2 b102) b339 b291 b289 b337

theorem d20893 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 27 ∨ ¬ v 138 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b26 : v 26 := u9x0 (d20887 v h) (neg2 b87) b333 b285 (neg2 b101) b331 b283 b411 b60
  have b95 : ¬ v 95 := u4x0 (d10461 v h) (neg2 b26) (neg2 b27) (neg2 b138)
  have b252 : ¬ v 252 := u18x0 (d20892 v h) (neg2 b26) (neg2 b27) (neg2 b93) b333 b285 b291 b339 (neg2 b17) (neg2 b3) b208 (neg2 b6) b444 b331 b283 (neg2 b58) b443 b60
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b257 : v 257 := u8x3 (d18302 v h) b95 b81 (neg2 b17) b21 (neg2 b3) b252 b10
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b34 : v 34 := u9x0 (d20088 v h) (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b79 : ¬ v 79 := u6x2 (d18547 v h) b24 b32 (neg2 b93) (neg2 b102) b20
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b359 : ¬ v 359 := u7x0 (d18254 v h) (neg2 b87) b608 b30 b31 (neg2 b101) (neg2 b58)
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b305 : ¬ v 305 := u6x1 (d10192 v h) b12 b574 b572 b571 (neg2 b92)
  have b311 : v 311 := u5x0 (d10191 v h) b574 b572 b571 (neg2 b92)
  have b558 : v 558 := u5x1 (d10159 v h) b305 b556 b555 (neg2 b88)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b335 : ¬ v 335 := u3x1 h.g33.c2861 (neg2 b558) b35
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d20894 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 3 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u14x0 (d20884 v h) (neg2 b3) b208 (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b27 : v 27 := u15x0 (d20890 v h) (neg2 b138) (neg2 b3) b208 (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b87 : ¬ v 87 := u16x0 (d20893 v h) (neg2 b27) (neg2 b138) (neg2 b17) (neg2 b3) b208 (neg2 b6) (neg2 b508) b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b94 : v 94 := u17x1 (d20891 v h) b87 (neg2 b93) b253 b291 b339 (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 (neg2 b58) b443
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b252 : ¬ v 252 := u18x0 (d20892 v h) (neg2 b26) (neg2 b27) (neg2 b93) b333 b285 b291 b339 (neg2 b17) (neg2 b3) b208 (neg2 b6) b444 b331 b283 (neg2 b58) b443 b60
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d20895 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 173 ∨ v 94 ∨ v 138 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 58 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b8 : v 8 := u12x1 (d18565 v h) b2 b4 (neg2 b3) (neg2 b85) b26 (neg2 b17) b411 (neg2 b58) b138 (neg2 b101) b20
  have b253 : v 253 := u17x3 (d20891 v h) b87 b94 (neg2 b93) b291 b339 (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 (neg2 b58) b443
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d20896 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 173 ∨ v 94 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b253 : v 253 := u17x3 (d20891 v h) b87 b94 (neg2 b93) b291 b339 (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 (neg2 b58) b443
  have b8 : v 8 := u6x1 (d19530 v h) b94 (neg2 b3) b20 b87 (neg2 b17)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d20897 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 94 ∨ v 27 ∨ v 138 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 208 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 59 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b34 : v 34 := u14x0 (d20160 v h) (neg2 b137) (neg2 b173) (neg2 b85) (neg2 b102) b258 b4 (neg2 b17) (neg2 b508) (neg2 b3) b21 (neg2 b58) (neg2 b6) b10
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b26 : v 26 := u16x0 (d20895 v h) (neg2 b173) b94 b138 b4 (neg2 b17) (neg2 b3) b208 (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 (neg2 b58) b2
  have b87 : v 87 := u14x0 (d20896 v h) (neg2 b173) b94 (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 (neg2 b58) b443
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  have b5 : v 5 := u9x3 (d19763 v h) (neg2 b87) b339 (neg2 b58) b443 b27 (neg2 b101) b444 b291
  have b79 : ¬ v 79 := u9x0 (d20888 v h) (neg2 b87) b27 b291 b339 b19 (neg2 b101) b444 b443
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b95 : ¬ v 95 := u8x5 (d17745 v h) b33 (neg2 b87) b328 b280 b25 b1 (neg2 b58)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b257 : v 257 := u8x3 (d18302 v h) b95 b81 (neg2 b17) b21 (neg2 b3) b252 b10
  have b39 : ¬ v 39 := u4x3 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34)
  have b86 : ¬ v 86 := u17x4 (d18288 v h) (neg2 b26) (neg2 b3) (neg2 b17) b19 b253 (neg2 b31) b252 b20 b547 b507 b575 b443 (neg2 b29) b444 (neg2 b18) b10
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b35 : v 35 := u5x1 (d18904 v h) b193 b194 b192 b79
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b323 : v 323 := u10x0 (d20099 v h) b15 (neg2 b102) (neg2 b93) b2 (neg2 b26) b20 b59 (neg2 b58) (neg2 b18)
  have b317 : ¬ v 317 := u5x1 (d18856 v h) b319 b40 b321 (neg2 b88)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d20898 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 27 ∨ v 138 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 208 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b173 : ¬ v 173 := u20x0 (d20897 v h) b94 b27 b138 (neg2 b17) (neg2 b3) b208 b25 (neg2 b6) (neg2 b508) b20 (neg2 b29) b10 b59 (neg2 b68) b21 b444 (neg2 b58) b2 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b8 : v 8 := u6x1 (d19530 v h) b94 (neg2 b3) b20 b87 (neg2 b17)
  have b253 : v 253 := u10x4 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b252 b217 b20 (neg2 b68) b10
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b34 : v 34 := u15x0 (d20166 v h) (neg2 b102) (neg2 b95) (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b311 : ¬ v 311 := u8x0 (d18253 v h) (neg2 b86) b22 b23 b548 b547 b443 b444
  have b586 : v 586 := u5x1 (d10215 v h) b311 (neg2 b95) b584 b583
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b445 : v 445 := u5x2 (d10348 v h) b23 (neg2 b359) b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2782 (neg2 b359) b23
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547 b550

theorem d20900 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 94 ∨ v 27 ∨ v 19 ∨ ¬ v 101 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u9x9 (d19105 v h) (neg2 b86) (neg2 b101) b27 (neg2 b94) b337 b443 b444 b289 b19

theorem d20901 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 5 ∨ ¬ v 35 ∨ ¬ v 95 ∨ ¬ v 86 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 612 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  exact u8x8 (d20873 v h) b15 b369 b321 b24 (neg2 b102) (neg2 b86) b612 (neg2 b58)

theorem d20902 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 138 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 208 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b94 : v 94 := u17x0 (d20898 v h) b27 b138 (neg2 b17) (neg2 b3) b208 b25 (neg2 b6) (neg2 b508) b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b34 : v 34 := u15x0 (d20166 v h) (neg2 b102) (neg2 b95) (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b38 : ¬ v 38 := u4x3 h.g5.c431 (neg2 b26) (neg2 b30) (neg2 b34)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b35 : v 35 := u5x1 (d18904 v h) b193 b194 b192 b79
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b5 : v 5 := u8x0 (d20900 v h) (neg2 b94) b27 b19 (neg2 b101) b444 (neg2 b58) b443
  have b16 : ¬ v 16 := u11x0 (d20901 v h) (neg2 b5) (neg2 b35) (neg2 b95) (neg2 b86) (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) b612 (neg2 b58)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  exact u9x9 (d18733 v h) b23 b364 b580 (neg2 b94) (neg2 b86) b361 b313 b316 b579

theorem d20903 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 94 ∨ ¬ v 27 ∨ v 138 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b26 : v 26 := u16x0 (d20895 v h) (neg2 b173) b94 b138 b4 (neg2 b17) (neg2 b3) b208 (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 (neg2 b58) b2
  have b87 : v 87 := u14x0 (d20896 v h) (neg2 b173) b94 (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 (neg2 b58) b443
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b34 : v 34 := u14x0 (d20160 v h) (neg2 b137) (neg2 b173) (neg2 b85) (neg2 b102) b258 b4 (neg2 b17) (neg2 b508) (neg2 b3) b21 (neg2 b58) (neg2 b6) b10
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b257 : v 257 := u8x3 (d18302 v h) b95 b81 (neg2 b17) b21 (neg2 b3) b252 b10
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b79 : ¬ v 79 := u6x2 (d18547 v h) b24 b32 (neg2 b93) (neg2 b102) b20
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b359 : ¬ v 359 := u7x0 (d18254 v h) (neg2 b87) b608 b30 b31 (neg2 b101) (neg2 b58)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b287 : ¬ v 287 := u6x1 (d10203 v h) b19 b576 b578 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b610 : v 610 := u6x2 (d10266 v h) b31 (neg2 b311) b608 (neg2 b101) b607
  have b365 : ¬ v 365 := u5x1 (d10349 v h) b24 b445 b443 b444
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d20904 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 27 ∨ v 138 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b173 : ¬ v 173 := u18x0 (d20903 v h) b94 (neg2 b27) b138 (neg2 b17) (neg2 b3) b208 (neg2 b6) (neg2 b508) b20 b576 b10 (neg2 b68) b21 b444 (neg2 b58) b2 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b253 : v 253 := u10x4 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b252 b217 b20 (neg2 b68) b10
  have b8 : v 8 := u7x0 (d19059 v h) b94 (neg2 b3) b217 b20 (neg2 b17) b222
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b34 : v 34 := u15x0 (d20166 v h) (neg2 b102) (neg2 b95) (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b311 : ¬ v 311 := u8x0 (d18253 v h) (neg2 b86) b22 b23 b548 b547 b443 b444
  have b586 : v 586 := u5x1 (d10215 v h) b311 (neg2 b95) b584 b583
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b445 : v 445 := u5x2 (d10348 v h) b23 (neg2 b359) b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2782 (neg2 b359) b23
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547 b550

theorem d20905 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 26 ∨ ¬ v 94 ∨ ¬ v 27 ∨ ¬ v 137 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 194 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 59 ∨ v 21 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b34 : v 34 := u14x0 (d20160 v h) (neg2 b137) (neg2 b173) (neg2 b85) (neg2 b102) b258 b4 (neg2 b17) (neg2 b508) (neg2 b3) b21 (neg2 b58) (neg2 b6) b10
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b257 : v 257 := u8x3 (d18302 v h) b95 b81 (neg2 b17) b21 (neg2 b3) b252 b10
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b79 : ¬ v 79 := u6x2 (d18547 v h) b24 b32 (neg2 b93) (neg2 b102) b20
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b1 : v 1 := u8x6 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 (neg2 b58)
  have b311 : v 311 := u9x0 (d18258 v h) (neg2 b94) b608 b25 b31 (neg2 b93) b576 (neg2 b101) (neg2 b58)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b554 : v 554 := u6x2 (d10155 v h) b31 (neg2 b311) b552 b551 (neg2 b87)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  exact u3x3 h.g32.c2818 (neg2 b554) (neg2 b323) b25

theorem d20906 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 94 ∨ ¬ v 27 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 612 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  exact u8x8 (d20873 v h) b15 b369 b321 b24 (neg2 b102) (neg2 b86) b612 (neg2 b58)

theorem d20907 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b25 : ¬ v 25 := u12x0 (d20878 v h) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b17 : v 17 := u14x0 (d20884 v h) (neg2 b3) b208 (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b138 : ¬ v 138 := u14x0 (d20894 v h) (neg2 b3) b208 (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b27 : v 27 := u16x0 (d20902 v h) b138 (neg2 b17) (neg2 b3) b208 b25 (neg2 b6) (neg2 b508) b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b94 : v 94 := u16x0 (d20904 v h) (neg2 b27) b138 (neg2 b17) (neg2 b3) b208 (neg2 b6) (neg2 b508) b20 b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b173 : ¬ v 173 := u21x0 (d20905 v h) (neg2 b26) (neg2 b94) (neg2 b27) (neg2 b137) b4 (neg2 b17) (neg2 b3) b194 (neg2 b102) (neg2 b101) b25 (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b59 b21 (neg2 b58)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b34 : v 34 := u15x0 (d20166 v h) (neg2 b102) (neg2 b95) (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b5 : v 5 := u15x11 (d18453 v h) (neg2 b34) (neg2 b26) b35 b584 (neg2 b63) (neg2 b95) (neg2 b17) b583 (neg2 b377) b443 b59 (neg2 b29) b444 (neg2 b18)
  have b16 : ¬ v 16 := u11x0 (d20906 v h) (neg2 b5) (neg2 b86) (neg2 b94) (neg2 b27) (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) b612 (neg2 b58)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  exact u9x9 (d18733 v h) b23 b364 b580 (neg2 b94) (neg2 b86) b361 b313 b316 b579

theorem d20908 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 3 ∨ ¬ v 6 ∨ v 572 ∨ v 544 ∨ v 20 ∨ v 576 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u10x0 (d20108 v h) b60 b17 b576 b572 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  exact u9x9 (d20869 v h) b17 (neg2 b12) b3 (neg2 b85) (neg2 b6) b544 b20 b444 (neg2 b58)

theorem d20909 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 35 ∨ v 27 ∨ v 19 ∨ v 333 ∨ v 285 ∨ v 291 ∨ v 339 ∨ ¬ v 173 ∨ v 208 ∨ v 608 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b257 : v 257 := u12x7 (d19831 v h) b35 b24 b339 (neg2 b101) b27 b444 b21 b20 b291 b443 (neg2 b93)
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b34 : v 34 := u9x0 (d20088 v h) (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411
  have b26 : v 26 := u9x0 (d20887 v h) (neg2 b87) b333 b285 (neg2 b101) b331 b283 b411 b60
  have b79 : ¬ v 79 := u9x0 (d20888 v h) (neg2 b87) b27 b291 b339 b19 (neg2 b101) b444 b443
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  exact u13x13 (d20856 v h) b35 b79 (neg2 b34) b30 (neg2 b88) b27 (neg2 b173) b194 (neg2 b101) b608 b20 (neg2 b58) (neg2 b18)

theorem d20910 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 27 ∨ ¬ v 4 ∨ ¬ v 138 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 10 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b34 : v 34 := u9x0 (d20088 v h) (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411
  have b8 : ¬ v 8 := u13x0 (d20886 v h) b22 (neg2 b88) (neg2 b12) (neg2 b93) b291 b339 (neg2 b102) (neg2 b6) (neg2 b508) b444 (neg2 b58) b443
  have b38 : ¬ v 38 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b34)
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b5 : v 5 := u9x6 (d18217 v h) (neg2 b138) (neg2 b87) (neg2 b58) b443 b27 (neg2 b101) b444 (neg2 b18)
  have b11 : v 11 := u8x0 (d20885 v h) b556 b310 b358 b22 (neg2 b88) (neg2 b93) (neg2 b58)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d20911 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 4 ∨ ¬ v 138 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b19 : ¬ v 19 := u4x3 h.g2.c176 (neg2 b4) (neg2 b6) (neg2 b18)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b16 : v 16 := u12x0 (d20910 v h) b27 (neg2 b4) (neg2 b138) b208 (neg2 b6) (neg2 b508) b10 b444 b2 b60 (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b35 : v 35 := u17x1 (d20909 v h) b24 b27 b19 b333 b285 b291 b339 (neg2 b173) b208 b608 b20 b21 b444 b2 b60 (neg2 b18)
  have b257 : v 257 := u5x0 (d18780 v h) b81 b21 b258 b259
  have b34 : ¬ v 34 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b35)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  exact u10x10 (d19505 v h) b283 b331 b285 b286 b334 b34 b411 b333 (neg2 b88) b60

theorem d20912 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 3 ∨ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b4 : v 4 := u6x1 (d20094 v h) (neg2 b92) b60 b572 b3 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b27 : v 27 := u13x0 (d20911 v h) (neg2 b4) (neg2 b138) b208 (neg2 b6) (neg2 b508) b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b27)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b87 : ¬ v 87 := u9x1 (d20887 v h) b26 b333 b285 (neg2 b101) b331 b283 b411 b60
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c181 (neg2 b4) (neg2 b18) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u4x2 (d18863 v h) b218 b217 b219
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b34 : ¬ v 34 := u3x1 (d18685 v h) (neg2 b4) (neg2 b8)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  exact u10x10 (d19505 v h) b283 b331 b285 b286 b334 b34 b411 b333 (neg2 b88) b60

theorem d20913 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 19 ∨ ¬ v 16 ∨ v 35 ∨ ¬ v 93 ∨ v 27 ∨ ¬ v 12 ∨ ¬ v 85 ∨ v 3 ∨ ¬ v 101 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : v 4 := u13x1 (d18527 v h) b26 (neg2 b16) b608 (neg2 b63) (neg2 b85) b3 b544 (neg2 b68) b543 b411 (neg2 b101) b10
  have b24 : ¬ v 24 := u11x1 (d20851 v h) (neg2 b16) b26 b3 (neg2 b85) (neg2 b101) (neg2 b508) b10 (neg2 b68) (neg2 b58) (neg2 b18)
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b257 : v 257 := u12x7 (d19831 v h) b35 b24 b339 (neg2 b101) b27 b444 b21 b20 b291 b443 (neg2 b93)
  exact u2x2 h.g14.c1229 (neg2 b257) b22

theorem d20914 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 26 ∨ ¬ v 16 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 3 ∨ v 144 ∨ ¬ v 102 ∨ v 572 ∨ v 544 ∨ v 20 ∨ v 59 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b15 : v 15 := u10x1 (d20099 v h) b323 (neg2 b102) (neg2 b93) b2 (neg2 b26) b20 b59 (neg2 b58) (neg2 b18)
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : ¬ v 11 := u4x0 h.g0.c27 (neg2 b15) (neg2 b12) (neg2 b16)
  exact u2x2 h.g9.c787 (neg2 b142) b11

theorem d20915 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 16 ∨ v 35 ∨ ¬ v 93 ∨ v 27 ∨ ¬ v 85 ∨ v 3 ∨ v 144 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b26 : v 26 := u19x0 (d20913 v h) b19 (neg2 b16) b35 (neg2 b93) b27 (neg2 b12) (neg2 b85) b3 (neg2 b101) (neg2 b508) b20 b10 (neg2 b68) b21 b444 (neg2 b58) b443 (neg2 b18)
  have b4 : v 4 := u15x0 (d20914 v h) (neg2 b26) (neg2 b16) (neg2 b93) (neg2 b85) b3 b144 (neg2 b102) b572 b544 b20 b59 b2 b60 (neg2 b18)
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  exact u12x12 (d19831 v h) b35 b24 b339 (neg2 b101) b27 b444 b21 b257 b20 b291 b443 (neg2 b93)

theorem d20916 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 173 ∨ v 27 ∨ ¬ v 85 ∨ v 3 ∨ v 144 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b19 : v 19 := u18x0 (d20915 v h) (neg2 b16) b35 (neg2 b93) b27 (neg2 b85) b3 b144 (neg2 b102) (neg2 b101) (neg2 b508) b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b26 : v 26 := u13x0 (d18527 v h) b4 (neg2 b16) b608 (neg2 b63) (neg2 b85) b3 b544 (neg2 b68) b543 b411 (neg2 b101) b10
  exact u15x15 (d20914 v h) b4 (neg2 b26) (neg2 b16) (neg2 b93) (neg2 b85) b3 b144 (neg2 b102) b572 b544 b20 b59 b2 b60 (neg2 b18)

theorem d20917 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 16 ∨ v 223 ∨ ¬ v 137 ∨ v 3 ∨ ¬ v 101 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b24 : ¬ v 24 := u11x1 (d20851 v h) (neg2 b16) b26 b3 (neg2 b85) (neg2 b101) (neg2 b508) b10 (neg2 b68) (neg2 b58) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  exact u4x4 (d18864 v h) b224 b223 b222 b20

theorem d20918 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 27 ∨ ¬ v 137 ∨ v 3 ∨ v 144 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b35 : v 35 := u17x0 (d20916 v h) (neg2 b173) b27 (neg2 b85) b3 b144 (neg2 b102) (neg2 b101) (neg2 b6) (neg2 b508) b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b26 : v 26 := u12x0 (d20917 v h) (neg2 b16) b223 (neg2 b137) b3 (neg2 b101) (neg2 b508) b20 b10 (neg2 b68) (neg2 b58) (neg2 b18)
  have b4 : v 4 := u15x0 (d20914 v h) (neg2 b26) (neg2 b16) (neg2 b93) (neg2 b85) b3 b144 (neg2 b102) b572 b544 b20 b59 b2 b60 (neg2 b18)
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  exact u4x4 (d18864 v h) b224 b223 b222 b20

theorem d20919 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 138 ∨ v 3 ∨ v 144 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b173 : ¬ v 173 := u16x0 (d20918 v h) b27 (neg2 b137) b3 b144 (neg2 b102) (neg2 b101) (neg2 b6) (neg2 b508) b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b4 : v 4 := u16x3 (d18528 v h) b60 b25 b2 b608 (neg2 b85) b3 b544 (neg2 b172) b138 (neg2 b58) b543 b443 (neg2 b101) b27 b444
  have b5 : ¬ v 5 := u14x11 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g2.c176 (neg2 b4) (neg2 b6) (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b94 : ¬ v 94 := u8x1 (d20900 v h) b5 b27 b19 (neg2 b101) b444 (neg2 b58) b443
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c181 (neg2 b4) (neg2 b18) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u4x2 (d18863 v h) b218 b217 b219
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  exact u10x10 (d18741 v h) b339 (neg2 b86) b289 b337 (neg2 b102) b35 b443 b19 b444 b291

theorem d20920 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u12x0 (d20878 v h) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b3 : ¬ v 3 := u13x0 (d20907 v h) b208 (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u12x0 (d20912 v h) b3 b208 (neg2 b6) (neg2 b508) b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b27 : v 27 := u16x0 (d20919 v h) b138 b3 b144 (neg2 b102) (neg2 b101) b25 (neg2 b6) (neg2 b508) b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b4 : v 4 := u11x4 (d18451 v h) b60 b608 (neg2 b101) b25 b3 b544 (neg2 b85) (neg2 b27) (neg2 b58) (neg2 b6)
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b27)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  exact u14x14 (d18562 v h) b3 b222 (neg2 b85) b26 (neg2 b508) b543 b411 (neg2 b68) (neg2 b101) (neg2 b27) b20 (neg2 b18) (neg2 b6) b10

theorem d20921 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 63 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c176 (neg2 b4) (neg2 b6) (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g2.c169 (neg2 b3) (neg2 b4) (neg2 b18)
  exact u9x9 (d20585 v h) b19 b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444

theorem d20922 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 35 ∨ ¬ v 26 ∨ v 292 ∨ v 340 ∨ v 189 ∨ ¬ v 102 ∨ v 339 ∨ v 291 ∨ v 27 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 137 ∨ v 193 ∨ ¬ v 172 ∨ v 188 ∨ ¬ v 508 ∨ v 548 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b34 : v 34 := u15x0 (d20166 v h) (neg2 b102) (neg2 b95) (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  exact u4x4 h.g5.c431 (neg2 b26) (neg2 b30) (neg2 b34) (neg2 b38)

theorem d20923 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 26 ∨ ¬ v 101 ∨ ¬ v 102 ∨ v 339 ∨ v 291 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 137 ∨ v 193 ∨ ¬ v 172 ∨ v 188 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b4 : ¬ v 4 := u8x0 (d20921 v h) (neg2 b3) (neg2 b6) (neg2 b63) b21 b444 (neg2 b58) (neg2 b18)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b19 : v 19 := u24x0 (d20922 v h) b35 (neg2 b26) b292 b340 b189 (neg2 b102) b339 b291 b27 b4 (neg2 b3) (neg2 b137) b193 (neg2 b172) b188 (neg2 b508) b548 b10 b21 b444 b2 b60 (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b30 : ¬ v 30 := u19x1 (d20866 v h) b35 b17 b27 (neg2 b3) (neg2 b137) (neg2 b172) (neg2 b102) (neg2 b101) (neg2 b6) (neg2 b508) b20 b10 b59 b21 b444 (neg2 b58) b2 (neg2 b18)
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  exact u2x2 h.g11.c953 (neg2 b187) b30

theorem d20924 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 35 ∨ ¬ v 101 ∨ ¬ v 102 ∨ v 27 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 10 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ v 136 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b5 : v 5 := u8x0 (d20900 v h) (neg2 b94) b27 b19 (neg2 b101) b444 (neg2 b58) b443
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b16 : ¬ v 16 := u11x0 (d20901 v h) (neg2 b5) (neg2 b35) (neg2 b95) (neg2 b86) (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) b612 (neg2 b58)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  exact u9x9 (d18733 v h) b23 b364 b580 (neg2 b94) (neg2 b86) b361 b313 b316 b579

theorem d20925 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 102 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 208 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b4 : ¬ v 4 := u8x0 (d20921 v h) (neg2 b3) (neg2 b6) (neg2 b63) b21 b444 (neg2 b58) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b35 : v 35 := u21x0 (d20923 v h) (neg2 b26) (neg2 b101) (neg2 b102) b339 b291 b27 (neg2 b3) (neg2 b137) b193 (neg2 b172) b188 (neg2 b6) (neg2 b508) b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b19 : v 19 := u18x0 (d20924 v h) (neg2 b35) (neg2 b101) (neg2 b102) b27 (neg2 b3) b252 (neg2 b208) (neg2 b6) (neg2 b508) b10 (neg2 b68) b21 b444 b136 (neg2 b58) b443 (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b1 : v 1 := u7x0 (d18425 v h) b17 b25 (neg2 b101) (neg2 b86) (neg2 b94) (neg2 b58)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u12x12 (d18475 v h) (neg2 b101) (neg2 b137) (neg2 b172) b339 b291 b27 b289 b337 b443 b444 (neg2 b19) (neg2 b18)

theorem d20926 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 101 ∨ ¬ v 102 ∨ v 27 ∨ ¬ v 3 ∨ v 252 ∨ v 217 ∨ ¬ v 172 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b40 : ¬ v 40 := u3x2 (d18728 v h) (neg2 b16) (neg2 b8)
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b15 : v 15 := u8x0 (d20873 v h) b369 b321 b24 (neg2 b102) (neg2 b86) b612 (neg2 b58)
  have b5 : ¬ v 5 := u4x0 h.g0.c18 (neg2 b15) (neg2 b6) (neg2 b16)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u12x12 (d20380 v h) b27 b218 b219 (neg2 b102) (neg2 b94) (neg2 b172) b19 b289 b337 b444 b443 (neg2 b6)

theorem d20927 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 208 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b101 : ¬ v 101 := u15x0 (d20925 v h) (neg2 b102) b27 (neg2 b3) (neg2 b208) b25 (neg2 b6) (neg2 b508) b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b19 : v 19 := u18x0 (d20926 v h) b101 (neg2 b102) b27 (neg2 b3) b252 b217 (neg2 b172) (neg2 b94) (neg2 b6) (neg2 b508) b20 b10 b21 b444 (neg2 b58) b443 (neg2 b18)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b8 : v 8 := u6x0 (d17957 v h) b136 b218 b219 (neg2 b208) (neg2 b68)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b40 : ¬ v 40 := u3x2 (d18728 v h) (neg2 b16) (neg2 b8)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b15 : v 15 := u8x0 (d20873 v h) b369 b321 b24 (neg2 b102) (neg2 b86) b612 (neg2 b58)
  have b5 : ¬ v 5 := u4x0 h.g0.c18 (neg2 b15) (neg2 b6) (neg2 b16)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b35 : v 35 := u12x2 (d18417 v h) (neg2 b102) (neg2 b137) b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)
  exact u3x3 (d18657 v h) (neg2 b35) (neg2 b8) (neg2 b6)

theorem d20928 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 3 ∨ v 252 ∨ v 257 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 10 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b19 : ¬ v 19 := u8x4 (d18436 v h) b81 b102 b252 b21 b257 (neg2 b6) b10
  have b17 : ¬ v 17 := u8x3 (d20165 v h) b102 b252 b257 b81 (neg2 b3) b21 b10
  exact u9x9 (d20585 v h) b19 b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444

theorem d20929 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 548 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b102 : v 102 := u11x0 (d20928 v h) (neg2 b3) b252 b257 (neg2 b6) (neg2 b508) b10 b21 b444 (neg2 b58) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b4 : ¬ v 4 := u8x0 (d20921 v h) (neg2 b3) (neg2 b6) (neg2 b63) b21 b444 (neg2 b58) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b34 : v 34 := u15x0 (d20166 v h) (neg2 b102) (neg2 b95) (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b5 : v 5 := u15x11 (d18453 v h) (neg2 b34) (neg2 b26) b35 b584 (neg2 b63) (neg2 b95) (neg2 b17) b583 (neg2 b377) b443 b59 (neg2 b29) b444 (neg2 b18)
  have b16 : ¬ v 16 := u11x0 (d20906 v h) (neg2 b5) (neg2 b86) (neg2 b94) (neg2 b27) (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) b612 (neg2 b58)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  exact u9x9 (d18733 v h) b23 b364 b580 (neg2 b94) (neg2 b86) b361 b313 b316 b579

theorem d20930 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 101 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 252 ∨ v 217 ∨ ¬ v 172 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 59 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b102 : v 102 := u11x0 (d20928 v h) (neg2 b3) b252 b257 (neg2 b6) (neg2 b508) b10 b21 b444 (neg2 b58) (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b5 : ¬ v 5 := u11x1 (d20906 v h) (neg2 b16) (neg2 b86) (neg2 b94) (neg2 b27) (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) b612 (neg2 b58)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u18x18 (d18442 v h) b35 b81 (neg2 b102) b252 (neg2 b27) b19 (neg2 b172) b79 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10

theorem d20931 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 208 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b102 : v 102 := u11x0 (d20928 v h) (neg2 b3) b252 b257 (neg2 b6) (neg2 b508) b10 b21 b444 (neg2 b58) (neg2 b18)
  have b27 : v 27 := u14x1 (d20927 v h) (neg2 b102) (neg2 b3) (neg2 b208) b25 (neg2 b6) (neg2 b508) b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b101 : ¬ v 101 := u16x0 (d20929 v h) (neg2 b27) (neg2 b3) (neg2 b137) (neg2 b172) (neg2 b94) (neg2 b6) (neg2 b508) b548 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b19 : v 19 := u19x0 (d20930 v h) b101 (neg2 b27) (neg2 b3) b252 b217 (neg2 b172) (neg2 b94) (neg2 b6) (neg2 b508) b20 (neg2 b29) b10 b59 b21 b444 (neg2 b58) b443 (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b8 : v 8 := u6x0 (d17957 v h) b136 b218 b219 (neg2 b208) (neg2 b68)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b5 : v 5 := u18x12 (d20406 v h) (neg2 b508) b35 b584 (neg2 b27) (neg2 b102) (neg2 b16) b252 (neg2 b172) b59 b17 (neg2 b3) (neg2 b29) (neg2 b58) b444 b443 (neg2 b6) b10
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  exact u8x8 (d20873 v h) b15 b369 b321 b24 (neg2 b102) (neg2 b86) b612 (neg2 b58)

theorem d20932 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 27 ∨ ¬ v 17 ∨ v 3 ∨ ¬ v 208 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 10 ∨ v 69 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b5 : ¬ v 5 := u14x11 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b11 : v 11 := u13x1 (d20097 v h) b2 (neg2 b85) (neg2 b172) b138 b60 b548 b544 b59 b3 (neg2 b58) b444 (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b19 : ¬ v 19 := u15x10 (d18472 v h) (neg2 b102) (neg2 b508) (neg2 b137) b3 (neg2 b172) b339 b291 b61 (neg2 b68) b444 b5 (neg2 b18) (neg2 b6) b10
  have b101 : ¬ v 101 := u8x4 (d20900 v h) b5 (neg2 b94) b27 b19 b444 (neg2 b58) b443
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b23 : ¬ v 23 := u17x2 (d20876 v h) b27 (neg2 b102) b219 (neg2 b17) (neg2 b11) b5 b3 (neg2 b208) (neg2 b6) (neg2 b508) b10 b69 b444 b2 b60 (neg2 b18)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d20933 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 11 ∨ v 3 ∨ v 257 ∨ ¬ v 85 ∨ ¬ v 508 ∨ v 10 ∨ v 59 ∨ v 21 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b4 : ¬ v 4 := u4x0 h.g2.c180 (neg2 b14) (neg2 b18) (neg2 b23)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  exact u4x4 h.g4.c376 (neg2 b18) (neg2 b23) (neg2 b42) (neg2 b47)

theorem d20934 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b600 : ¬ v 600 := u3x0 h.g37.c3318 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b25 : ¬ v 25 := u12x0 (d20878 v h) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b208 : v 208 := u12x0 (d20920 v h) (neg2 b6) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b3 : ¬ v 3 := u13x0 (d20931 v h) (neg2 b208) b25 (neg2 b6) (neg2 b508) b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b17 : v 17 := u11x0 (d20908 v h) b3 (neg2 b6) b572 b544 b20 b576 b444 b2 b60 (neg2 b18)
  have b11 : v 11 := u13x1 (d20097 v h) b2 (neg2 b85) (neg2 b172) b138 b60 b548 b544 b59 b3 (neg2 b58) b444 (neg2 b18)
  have b5 : ¬ v 5 := u14x11 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b102 : v 102 := u12x0 (d20933 v h) (neg2 b11) b3 b257 (neg2 b85) (neg2 b508) b10 b59 b21 b2 b60 (neg2 b18)
  have b27 : v 27 := u14x1 (d20932 v h) (neg2 b102) (neg2 b17) b3 (neg2 b208) (neg2 b6) (neg2 b508) b20 b10 b69 b444 b2 b60 (neg2 b18)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b26 : v 26 := u13x1 (d20877 v h) (neg2 b27) b5 b3 b153 (neg2 b6) b600 b544 (neg2 b29) b59 (neg2 b68) (neg2 b58) b60
  have b4 : v 4 := u7x1 (d18341 v h) (neg2 b323) b544 b60 (neg2 b85) b3 b543
  exact u4x4 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d20936 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 17 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d20942 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 4 ∨ ¬ v 85 ∨ v 6 ∨ v 544 ∨ v 444 ∨ v 543 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d20943 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 85 ∨ v 6 ∨ v 544 ∨ v 444 ∨ v 543 ∨ v 411 ∨ v 443 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b413 : ¬ v 413 := u8x0 (d20942 v h) b4 (neg2 b85) b6 b544 b444 b543 b443
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d20944 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 4 ∨ v 184 ∨ ¬ v 93 ∨ v 182 ∨ v 6 ∨ v 576 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b14 : ¬ v 14 := u4x1 h.g2.c180 (neg2 b4) (neg2 b18) (neg2 b23)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d20945 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 23 ∨ ¬ v 14 ∨ ¬ v 4 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 6 ∨ v 608 ∨ v 576 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b26 : v 26 := u6x0 (d20635 v h) b608 b27 (neg2 b101) b444 b6
  have b31 : v 31 := u10x1 (d18055 v h) b23 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  exact u4x4 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b26) (neg2 b31)

theorem d20946 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b6 : ¬ v 6 := u11x0 (d20934 v h) (neg2 b508) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b4 : v 4 := u9x0 (d20943 v h) (neg2 b85) b6 b544 b444 b543 b411 b443 b60
  have b17 : v 17 := u12x0 (d20944 v h) (neg2 b4) b184 (neg2 b93) b182 b6 b576 (neg2 b68) b444 (neg2 b58) b443 (neg2 b18)
  have b3 : ¬ v 3 := u4x0 h.g2.c169 (neg2 b4) (neg2 b17) (neg2 b18)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c181 (neg2 b4) (neg2 b18) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : ¬ v 23 := u4x3 h.g2.c180 (neg2 b4) (neg2 b14) (neg2 b18)
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b27 : v 27 := u12x0 (d20945 v h) b23 (neg2 b14) (neg2 b4) (neg2 b101) (neg2 b93) b6 b608 b576 b444 (neg2 b58) b443
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b359 : ¬ v 359 := u3x1 h.g23.c2070 (neg2 b375) b13
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  exact u6x6 (d10202 v h) b22 (neg2 b305) b576 b578 b575 (neg2 b93)

theorem d20947 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 27 ∨ ¬ v 6 ∨ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b85 : ¬ v 85 := u10x3 (d18599 v h) b60 b4 (neg2 b3) b2 b508 b507 (neg2 b379) b373 b10
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u4x3 (d15548 v h) b2 b137 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b87 : v 87 := u12x2 (d20822 v h) b20 b373 (neg2 b3) b94 (neg2 b19) b508 b21 b444 (neg2 b6) b2 (neg2 b376)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b5 : v 5 := u9x6 (d18217 v h) (neg2 b138) (neg2 b87) (neg2 b58) b443 b27 (neg2 b101) b444 (neg2 b18)
  have b26 : v 26 := u9x0 (d20887 v h) (neg2 b87) b333 b285 (neg2 b101) b331 b283 b411 b60
  exact u19x19 (d20131 v h) b20 b213 b27 b189 (neg2 b101) (neg2 b29) (neg2 b93) b279 b327 b218 (neg2 b26) b508 (neg2 b68) b21 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)

theorem d20948 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 27 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b508 : ¬ v 508 := u10x0 (d20946 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b3 : ¬ v 3 := u12x0 (d20947 v h) b27 (neg2 b6) b508 b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b572 : v 572 := u6x3 (d20094 v h) (neg2 b92) b4 b60 b3 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b65 : v 65 := u2x1 h.g34.c3015 (neg2 b572)
  have b8 : v 8 := u2x1 (d18697 v h) (neg2 b572)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b17 : ¬ v 17 := u20x0 (d20112 v h) b27 (neg2 b101) (neg2 b102) (neg2 b93) b333 b285 b291 b339 (neg2 b92) (neg2 b33) b60 b2 b508 b3 b21 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b26 : ¬ v 26 := u11x0 (d18227 v h) b17 b508 (neg2 b31) (neg2 b93) b576 (neg2 b58) b443 (neg2 b29) b444 (neg2 b18)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b87 : ¬ v 87 := u9x1 (d20887 v h) b26 b333 b285 (neg2 b101) b331 b283 b411 b60
  have b544 : ¬ v 544 := u3x0 h.g31.c2725 (neg2 b65) b14
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b5 : ¬ v 5 := u8x6 (d20129 v h) b87 (neg2 b19) b20 b213 b223 b218 (neg2 b6)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b81 : v 81 := u12x1 (d18465 v h) (neg2 b138) b208 b27 b20 (neg2 b58) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b157 : v 157 := u21x8 (d18243 v h) b35 (neg2 b31) (neg2 b138) b612 (neg2 b24) (neg2 b19) b60 b21 (neg2 b102) b289 b337 b507 b411 (neg2 b377) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b12 : ¬ v 12 := u3x0 (d18668 v h) (neg2 b8) (neg2 b38)
  exact u6x6 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58) b60

theorem d20949 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 23 ∨ v 94 ∨ ¬ v 93 ∨ ¬ v 102 ∨ v 35 ∨ ¬ v 137 ∨ ¬ v 6 ∨ ¬ v 19 ∨ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b81 : v 81 := u13x7 (d20883 v h) b94 b87 (neg2 b18) (neg2 b137) (neg2 b19) (neg2 b102) (neg2 b6) b20 b10 b444 (neg2 b58) b443
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b39 : ¬ v 39 := u4x2 h.g4.c364 (neg2 b23) (neg2 b24) (neg2 b40)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b313 : ¬ v 313 := u3x0 h.g18.c1581 (neg2 b81) b39
  have b361 : ¬ v 361 := u3x0 h.g22.c1953 (neg2 b81) b39
  have b359 : ¬ v 359 := u5x0 (d18926 v h) b364 b14 b361 (neg2 b85)
  have b311 : ¬ v 311 := u5x1 (d18872 v h) b316 b313 b14 (neg2 b85)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d20950 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 102 ∨ v 79 ∨ v 17 ∨ v 35 ∨ ¬ v 137 ∨ v 27 ∨ ¬ v 6 ∨ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b87 : v 87 := u17x0 (d20949 v h) (neg2 b23) b94 (neg2 b93) (neg2 b102) b35 (neg2 b137) (neg2 b6) (neg2 b19) b508 b20 b576 b10 b444 (neg2 b58) b443 (neg2 b18)
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  exact u12x12 (d20715 v h) b31 b79 b508 b187 (neg2 b26) b444 (neg2 b18) b21 (neg2 b93) b507 b575 b443

theorem d20951 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 87 ∨ ¬ v 86 ∨ v 194 ∨ ¬ v 102 ∨ v 79 ∨ ¬ v 137 ∨ ¬ v 6 ∨ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b81 : v 81 := u13x7 (d20883 v h) b94 b87 (neg2 b18) (neg2 b137) (neg2 b19) (neg2 b102) (neg2 b6) b20 b10 b444 (neg2 b58) b443
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b34 : ¬ v 34 := u4x2 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b40)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b38 : ¬ v 38 := u3x2 (d18668 v h) (neg2 b12) (neg2 b8)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b307 : ¬ v 307 := u3x0 h.g17.c1535 (neg2 b81) b38
  have b355 : ¬ v 355 := u3x0 h.g21.c1907 (neg2 b81) b38
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b93 : ¬ v 93 := u9x7 (d18044 v h) b22 (neg2 b86) b310 b358 b355 b307 b548 b547
  exact u2x2 h.g11.c968 (neg2 b193) b93

theorem d20953 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 30 ∨ ¬ v 26 ∨ ¬ v 86 ∨ ¬ v 8 ∨ v 508 ∨ v 548 ∨ v 21 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g5.c431 (neg2 b26) (neg2 b30) (neg2 b38)
  have b12 : ¬ v 12 := u3x0 (d18668 v h) (neg2 b8) (neg2 b38)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  exact u5x5 (d9916 v h) b60 (neg2 b380) b12 b434 b433

theorem d20954 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 17 ∨ v 138 ∨ v 3 ∨ v 27 ∨ ¬ v 6 ∨ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b173 : ¬ v 173 := u17x0 (d20950 v h) (neg2 b102) b79 b17 b35 (neg2 b137) b27 (neg2 b6) b508 b20 b576 b10 b21 b444 (neg2 b58) b443 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b94 : v 94 := u16x0 (d20951 v h) b87 (neg2 b86) b194 (neg2 b102) b79 (neg2 b137) (neg2 b6) b508 b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b5 : v 5 := u15x11 (d18488 v h) (neg2 b102) b508 b339 b291 b61 (neg2 b172) b138 b35 (neg2 b68) b444 (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b544 : v 544 := u14x0 (d20122 v h) b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b22 : ¬ v 22 := u4x1 h.g3.c319 (neg2 b18) (neg2 b26) (neg2 b30)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b307 : ¬ v 307 := u2x0 h.g17.c1530 (neg2 b64)
  have b355 : ¬ v 355 := u2x0 h.g21.c1902 (neg2 b64)
  have b38 : ¬ v 38 := u10x0 (d20953 v h) (neg2 b30) (neg2 b26) (neg2 b86) (neg2 b8) b508 b548 b21 (neg2 b58) b60
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b93 : ¬ v 93 := u9x7 (d18044 v h) b22 (neg2 b86) b310 b358 b355 b307 b548 b547
  exact u2x2 h.g11.c968 (neg2 b193) b93

theorem d20955 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 212 ∨ v 193 ∨ ¬ v 172 ∨ v 339 ∨ v 291 ∨ ¬ v 94 ∨ v 79 ∨ v 138 ∨ v 3 ∨ v 61 ∨ ¬ v 6 ∨ v 508 ∨ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b5 : v 5 := u15x11 (d18488 v h) (neg2 b102) b508 b339 b291 b61 (neg2 b172) b138 b35 (neg2 b68) b444 (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b544 : v 544 := u14x0 (d20122 v h) b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b26 : ¬ v 26 := u10x2 (d20953 v h) (neg2 b38) (neg2 b30) (neg2 b86) (neg2 b8) b508 b548 b21 (neg2 b58) b60
  have b101 : ¬ v 101 := u8x3 (d18108 v h) b26 b4 (neg2 b94) (neg2 b85) b331 b283 b411
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b213 : v 213 := u4x0 (d18868 v h) b7 b214 b212
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d20956 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 138 ∨ v 3 ∨ v 27 ∨ ¬ v 6 ∨ v 508 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b604 : ¬ v 604 := u2x0 (d18706 v h) b20
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b208 : v 208 := u15x0 (d20954 v h) b17 b138 b3 b27 (neg2 b6) b508 b20 b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b102 : ¬ v 102 := u20x0 (d20955 v h) b212 b193 (neg2 b172) b339 b291 (neg2 b94) b79 b138 b3 b61 (neg2 b6) b508 b20 b10 b21 b444 b2 b60 (neg2 b18)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b81 : v 81 := u8x0 (d18436 v h) b102 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b101 : ¬ v 101 := u12x0 (d18475 v h) (neg2 b137) (neg2 b172) b339 b291 b27 b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b34 : ¬ v 34 := u4x2 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b39)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b38 : ¬ v 38 := u3x2 (d18668 v h) (neg2 b12) (neg2 b8)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b159 : v 159 := u5x2 (d18936 v h) b157 (neg2 b81) b34 b158
  have b194 : v 194 := u5x2 (d18904 v h) b193 b35 b192 b79
  have b40 : v 40 := u2x1 h.g9.c835 (neg2 b159)
  have b100 : v 100 := u2x1 h.g11.c971 (neg2 b194)
  have b24 : ¬ v 24 := u4x1 h.g4.c364 (neg2 b23) (neg2 b39) (neg2 b40)
  exact u10x10 (d20743 v h) b22 b24 (neg2 b100) (neg2 b86) b603 b547 b604 b548 b444 b443

theorem d20957 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 223 ∨ v 94 ∨ ¬ v 102 ∨ ¬ v 17 ∨ v 35 ∨ ¬ v 137 ∨ ¬ v 6 ∨ ¬ v 33 ∨ ¬ v 19 ∨ v 508 ∨ v 20 ∨ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b81 : v 81 := u13x7 (d20883 v h) b94 b87 (neg2 b18) (neg2 b137) (neg2 b19) (neg2 b102) (neg2 b6) b20 b10 b444 (neg2 b58) b443
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  exact u4x4 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33) (neg2 b40)

theorem d20958 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 253 ∨ v 258 ∨ v 257 ∨ v 252 ∨ ¬ v 6 ∨ ¬ v 19 ∨ v 10 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d20959 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 208 ∨ ¬ v 17 ∨ ¬ v 137 ∨ v 27 ∨ ¬ v 6 ∨ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b87 : v 87 := u17x0 (d20957 v h) b223 b94 (neg2 b102) (neg2 b17) b35 (neg2 b137) (neg2 b6) (neg2 b33) (neg2 b19) b508 b20 b10 b444 (neg2 b58) b443 (neg2 b18)
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b81 : v 81 := u9x0 (d20958 v h) b253 b258 b257 b252 (neg2 b6) (neg2 b19) b10 b21
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b24 : ¬ v 24 := u4x1 h.g4.c343 (neg2 b17) (neg2 b33) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g5.c445 (neg2 b29) (neg2 b37) (neg2 b40)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b79 : ¬ v 79 := u6x2 (d18547 v h) b24 b32 (neg2 b93) (neg2 b102) b20
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b31 : v 31 := u12x0 (d20715 v h) b79 b508 b187 (neg2 b26) b444 (neg2 b18) b21 (neg2 b93) b507 b575 b443
  have b86 : ¬ v 86 := u2x1 h.g12.c1090 (neg2 b222)
  have b39 : ¬ v 39 := u4x3 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  exact u5x5 (d18904 v h) b193 b35 b194 b192 b79

theorem d20960 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 17 ∨ ¬ v 137 ∨ v 27 ∨ ¬ v 6 ∨ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b3 : ¬ v 3 := u12x0 (d20947 v h) b27 (neg2 b6) b508 b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b173 : ¬ v 173 := u15x0 (d20959 v h) b208 (neg2 b17) (neg2 b137) b27 (neg2 b6) b508 b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b38 : ¬ v 38 := u3x2 (d18668 v h) (neg2 b12) (neg2 b8)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b158 : v 158 := u5x2 (d18849 v h) b78 b157 b34 b159
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b572 : v 572 := u6x3 (d20094 v h) (neg2 b92) b4 b60 b3 (neg2 b58)
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b65 : v 65 := u2x1 h.g34.c3015 (neg2 b572)
  have b31 : ¬ v 31 := u4x1 h.g5.c444 (neg2 b29) (neg2 b37) (neg2 b39)
  exact u2x2 (d18708 v h) b31 (neg2 b65)

theorem d20961 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 192 ∨ v 157 ∨ v 193 ∨ v 257 ∨ v 34 ∨ v 35 ∨ v 252 ∨ v 78 ∨ ¬ v 6 ∨ ¬ v 19 ∨ v 10 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b158 : v 158 := u5x2 (d18849 v h) b78 b157 b34 b159
  have b81 : ¬ v 81 := u5x0 (d18907 v h) b193 b35 b192 b194
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b95 : ¬ v 95 := u2x1 h.g9.c831 (neg2 b158)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  exact u9x9 (d20958 v h) b81 b253 b258 b257 b252 (neg2 b6) (neg2 b19) b10 b21

theorem d20962 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u10x0 (d20946 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b604 : ¬ v 604 := u2x0 (d18706 v h) b20
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b3 : ¬ v 3 := u12x0 (d20947 v h) b27 (neg2 b6) b508 b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b138 : ¬ v 138 := u12x0 (d20948 v h) b27 (neg2 b6) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b17 : v 17 := u14x0 (d20956 v h) b138 b3 b27 (neg2 b6) b508 b20 b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b208 : v 208 := u14x0 (d20960 v h) (neg2 b17) (neg2 b137) b27 (neg2 b6) b508 b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b38 : ¬ v 38 := u3x2 (d18668 v h) (neg2 b12) (neg2 b8)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b102 : ¬ v 102 := u13x0 (d20961 v h) b192 b157 b193 b257 b34 b35 b252 b78 (neg2 b6) (neg2 b19) b10 b21
  have b81 : v 81 := u8x0 (d18436 v h) b102 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b194 : v 194 := u5x4 (d18907 v h) (neg2 b81) b193 b35 b192
  have b100 : v 100 := u2x1 h.g11.c971 (neg2 b194)
  have b40 : v 40 := u2x1 h.g11.c973 (neg2 b194)
  have b24 : v 24 := u10x1 (d20743 v h) b22 (neg2 b100) (neg2 b86) b603 b547 b604 b548 b444 b443
  exact u4x4 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33) (neg2 b40)

theorem d20963 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b87 : ¬ v 87 := u9x1 (d20887 v h) b26 b333 b285 (neg2 b101) b331 b283 b411 b60
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b3 : ¬ v 3 := u12x3 (d20822 v h) b20 b373 b87 b94 (neg2 b19) b508 b21 b444 (neg2 b6) b2 (neg2 b376)
  have b5 : ¬ v 5 := u6x3 (d20355 v h) b94 b87 (neg2 b19) b20 (neg2 b6)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b85 : v 85 := u19x5 (d18245 v h) (neg2 b138) (neg2 b24) (neg2 b19) b26 b21 (neg2 b27) b208 b289 b337 b507 b411 (neg2 b377) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u6x6 (d18804 v h) (neg2 b281) b283 b4 (neg2 b85) b286 b285

theorem d20964 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 35 ∨ ¬ v 137 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 33 ∨ ¬ v 19 ∨ v 508 ∨ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 59 ∨ v 444 ∨ v 331 ∨ v 283 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b94 : ¬ v 94 := u8x2 (d18108 v h) b26 b4 (neg2 b101) (neg2 b85) b331 b283 b411
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b5 : ¬ v 5 := u6x3 (d20355 v h) b94 b87 (neg2 b19) b20 (neg2 b6)
  have b17 : ¬ v 17 := u17x4 (d20957 v h) b87 b223 b94 (neg2 b102) b35 (neg2 b137) (neg2 b6) (neg2 b33) (neg2 b19) b508 b20 b10 b444 (neg2 b58) b443 (neg2 b18)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d20965 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 30 ∨ v 79 ∨ ¬ v 23 ∨ ¬ v 86 ∨ v 193 ∨ ¬ v 94 ∨ v 580 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 19 ∨ v 508 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b95 : ¬ v 95 := u10x1 (d18747 v h) b304 b301 b349 b37 b21 b352 b508 (neg2 b86) b507
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b81 : v 81 := u9x0 (d20958 v h) b253 b258 b257 b252 (neg2 b6) (neg2 b19) b10 b21
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b39 : v 39 := u8x0 (d18483 v h) (neg2 b81) (neg2 b85) b580 b14 (neg2 b102) (neg2 b94) b579
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  exact u4x4 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34) (neg2 b39)

theorem d20966 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b27 : v 27 := u11x0 (d20962 v h) (neg2 b6) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u10x0 (d20946 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b138 : ¬ v 138 := u12x0 (d20963 v h) (neg2 b27) (neg2 b6) b508 b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b208 : v 208 := u18x0 (d20964 v h) b35 (neg2 b137) (neg2 b27) (neg2 b6) (neg2 b33) (neg2 b19) b508 b20 (neg2 b29) b10 b59 b444 b331 b283 (neg2 b58) b443 (neg2 b18)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u8x3 (d18108 v h) b26 b4 (neg2 b94) (neg2 b85) b331 b283 b411
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b3 : ¬ v 3 := u10x2 (d18599 v h) b60 b4 (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b544 : v 544 := u11x4 (d20908 v h) b17 b3 (neg2 b6) b572 b20 b576 b444 b2 b60 (neg2 b18)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b22 : ¬ v 22 := u4x1 h.g3.c324 (neg2 b19) (neg2 b27) (neg2 b30)
  have b390 : ¬ v 390 := u8x0 (d18433 v h) b17 b22 b548 (neg2 b86) b547 b443 b444
  have b102 : ¬ v 102 := u18x0 (d20965 v h) (neg2 b30) b79 (neg2 b23) (neg2 b86) b193 (neg2 b94) b580 (neg2 b85) (neg2 b6) (neg2 b19) b508 (neg2 b29) b10 b21 (neg2 b58) b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b5 : ¬ v 5 := u4x0 h.g0.c45 (neg2 b13) (neg2 b19) (neg2 b23)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : ¬ v 275 := u5x0 (d19910 v h) (neg2 b323) (neg2 b8) b508 b60
  exact u2x2 h.g23.c2087 (neg2 b389) b275

theorem d20967 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b508 : ¬ v 508 := u10x0 (d20946 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b27 : v 27 := u11x0 (d20962 v h) (neg2 b6) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b138 : ¬ v 138 := u12x0 (d20963 v h) (neg2 b27) (neg2 b6) b508 b20 (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b208 : v 208 := u18x0 (d20964 v h) b35 (neg2 b137) (neg2 b27) (neg2 b6) (neg2 b33) (neg2 b19) b508 b20 (neg2 b29) b10 b59 b444 b331 b283 (neg2 b58) b443 (neg2 b18)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b101 : ¬ v 101 := u8x3 (d18108 v h) b26 b4 (neg2 b94) (neg2 b85) b331 b283 b411
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b17 : v 17 := u11x0 (d20966 v h) (neg2 b6) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b95 : ¬ v 95 := u8x2 (d18419 v h) b39 b584 b35 b508 (neg2 b58) b443 b444
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b81 : v 81 := u9x0 (d20958 v h) b253 b258 b257 b252 (neg2 b6) (neg2 b19) b10 b21
  exact u8x8 (d18483 v h) b39 (neg2 b81) (neg2 b85) b580 b14 (neg2 b102) (neg2 b94) b579

theorem d20969 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 102 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 508 ∨ v 10 ∨ v 21 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u10x10 (d18396 v h) (neg2 b93) b349 b301 b352 b304 b21 (neg2 b85) b508 b507 b10

theorem d20970 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 26 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u10x0 (d20946 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b6 : ¬ v 6 := u10x0 (d20967 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b37 : v 37 := u8x0 (d20969 v h) (neg2 b102) (neg2 b93) (neg2 b85) b508 b10 b21 (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b37)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b4 : ¬ v 4 := u12x1 (d20944 v h) b17 b184 (neg2 b93) b182 b6 b576 (neg2 b68) b444 (neg2 b58) b443 (neg2 b18)
  have b31 : ¬ v 31 := u11x3 (d18227 v h) (neg2 b26) b17 b508 (neg2 b93) b576 (neg2 b58) b443 (neg2 b29) b444 (neg2 b18)
  have b544 : v 544 := u9x3 (d20943 v h) b4 (neg2 b85) b6 b444 b543 b411 b443 b60
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b187 : v 187 := u12x3 (d20715 v h) b31 b79 b508 (neg2 b26) b444 (neg2 b18) b21 (neg2 b93) b507 b575 b443
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b38 : ¬ v 38 := u10x0 (d20953 v h) (neg2 b30) (neg2 b26) (neg2 b86) (neg2 b8) b508 b548 b21 (neg2 b58) b60
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d20971 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 34 ∨ ¬ v 37 ∨ v 159 ∨ v 158 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b38 : ¬ v 38 := u4x3 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b37)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d20972 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u10x0 (d20946 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b6 : ¬ v 6 := u10x0 (d20967 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b37 : v 37 := u8x0 (d20969 v h) (neg2 b102) (neg2 b93) (neg2 b85) b508 b10 b21 (neg2 b58)
  have b28 : ¬ v 28 := u3x0 (d18722 v h) (neg2 b37) (neg2 b29)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b26 : v 26 := u6x0 (d20635 v h) b608 b27 (neg2 b101) b444 b6
  have b34 : ¬ v 34 := u4x2 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b37)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b17 : v 17 := u11x0 (d20970 v h) (neg2 b26) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b544 : ¬ v 544 := u6x0 (d20971 v h) b34 (neg2 b37) b159 b158 (neg2 b29)
  have b4 : v 4 := u9x0 (d20943 v h) (neg2 b85) b6 b544 b444 b543 b411 b443 b60
  have b3 : ¬ v 3 := u4x0 h.g2.c169 (neg2 b4) (neg2 b17) (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b8 : ¬ v 8 := u3x1 (d18668 v h) (neg2 b12) (neg2 b38)
  exact u4x4 (d18863 v h) b218 b217 b8 b219

theorem d20973 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : ¬ v 508 := u10x0 (d20946 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b6 : ¬ v 6 := u10x0 (d20967 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b37 : v 37 := u8x0 (d20969 v h) (neg2 b102) (neg2 b93) (neg2 b85) b508 b10 b21 (neg2 b58)
  have b28 : ¬ v 28 := u3x0 (d18722 v h) (neg2 b37) (neg2 b29)
  have b25 : ¬ v 25 := u4x0 h.g5.c424 (neg2 b29) (neg2 b33) (neg2 b37)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b27 : v 27 := u10x0 (d20972 v h) b20 (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  exact u2x2 h.g23.c2079 (neg2 b386) b323

theorem d20974 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 34 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b88 : ¬ v 88 := u9x1 (d20088 v h) b34 b333 b285 b331 b283 (neg2 b102) b60 b411
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b19 : ¬ v 19 := u9x6 (d20958 v h) b81 b253 b258 b257 b252 (neg2 b6) b10 b21
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  exact u6x6 (d20094 v h) (neg2 b92) b4 b60 b572 b3 (neg2 b58)

theorem d20975 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 24 ∨ ¬ v 20 ∨ v 59 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u7x1 (d20047 v h) b323 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b15 : v 15 := u7x2 (d20086 v h) b323 (neg2 b24) b2 b59 (neg2 b58) (neg2 b18)
  exact u4x4 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20) (neg2 b24)

theorem d20976 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 323 ∨ ¬ v 102 ∨ v 612 ∨ v 34 ∨ ¬ v 58 ∨ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d20977 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 257 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 508 ∨ ¬ v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b323 : v 323 := u7x0 (d20975 v h) (neg2 b24) (neg2 b20) b59 (neg2 b58) b2 (neg2 b18)
  have b33 : v 33 := u8x0 (d20976 v h) (neg2 b323) (neg2 b102) b612 b34 (neg2 b58) b2 b60
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  exact u8x8 (d18329 v h) b16 b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)

theorem d20978 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 102 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 508 ∨ ¬ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b138 : ¬ v 138 := u10x0 (d20974 v h) (neg2 b6) (neg2 b508) b34 b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b173 : ¬ v 173 := u11x0 (d20977 v h) b257 (neg2 b85) (neg2 b6) (neg2 b508) (neg2 b20) b21 b444 b2 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b5 : v 5 := u13x9 (d18492 v h) (neg2 b508) b60 b252 (neg2 b86) b138 (neg2 b20) (neg2 b68) b444 (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b101 : v 101 := u7x4 (d19633 v h) (neg2 b5) b8 (neg2 b6) b217 b7 b212
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b610 : ¬ v 610 := u8x0 (d20589 v h) b15 b59 b17 b27 (neg2 b382) b444 b443
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d20979 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 508 ∨ ¬ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b138 : ¬ v 138 := u10x0 (d20974 v h) (neg2 b6) (neg2 b508) b34 b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b173 : ¬ v 173 := u11x0 (d20977 v h) b257 (neg2 b85) (neg2 b6) (neg2 b508) (neg2 b20) b21 b444 b2 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b17 : v 17 := u12x0 (d20978 v h) (neg2 b102) b27 (neg2 b6) (neg2 b508) (neg2 b20) b10 b21 b444 b2 b60 (neg2 b18)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b323 : ¬ v 323 := u8x1 (d20976 v h) b33 (neg2 b102) b612 b34 (neg2 b58) b2 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b24 : ¬ v 24 := u7x1 (d20975 v h) b323 (neg2 b20) b59 (neg2 b58) b2 (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u7x4 (d16146 v h) b2 (neg2 b172) b138 (neg2 b374) (neg2 b58) b60
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b365 : ¬ v 365 := u5x1 (d10349 v h) b24 b445 b443 b444
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d20980 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 172 ∨ v 257 ∨ v 138 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b3 : ¬ v 3 := u11x1 (d20928 v h) b102 b252 b257 (neg2 b6) (neg2 b508) b10 b21 b444 (neg2 b58) (neg2 b18)
  have b11 : ¬ v 11 := u12x1 (d20933 v h) b102 b3 b257 (neg2 b85) (neg2 b508) b10 b59 b21 b2 b60 (neg2 b18)
  exact u13x13 (d20097 v h) b2 b11 (neg2 b85) (neg2 b172) b138 b60 b548 b544 b59 b3 (neg2 b58) b444 (neg2 b18)

theorem d20981 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 6 ∨ ¬ v 508 ∨ ¬ v 20 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b138 : ¬ v 138 := u10x0 (d20974 v h) (neg2 b6) (neg2 b508) b34 b10 b21 b444 b2 b60 (neg2 b18)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : ¬ v 173 := u11x0 (d20977 v h) b257 (neg2 b85) (neg2 b6) (neg2 b508) (neg2 b20) b21 b444 b2 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b102 : v 102 := u12x0 (d20980 v h) (neg2 b172) b257 b138 (neg2 b6) (neg2 b508) b10 b21 b444 b2 b60 (neg2 b18)
  have b27 : v 27 := u11x1 (d20979 v h) (neg2 b102) (neg2 b6) (neg2 b508) (neg2 b20) b10 b21 b444 b2 b60 (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b5 : v 5 := u13x9 (d18492 v h) (neg2 b508) b60 b252 (neg2 b86) b138 (neg2 b20) (neg2 b68) b444 (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b3 : v 3 := u14x8 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b94 : v 94 := u6x1 (d19920 v h) (neg2 b5) (neg2 b6) b8 b87 b7
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b101 : ¬ v 101 := u8x0 (d17688 v h) b25 (neg2 b94) (neg2 b86) b325 b277 b17 (neg2 b58)
  exact u7x7 (d19633 v h) (neg2 b5) b8 (neg2 b6) b217 b101 b7 b212

theorem d20982 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b138 : ¬ v 138 := u10x0 (d20974 v h) (neg2 b6) (neg2 b508) b34 b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b173 : ¬ v 173 := u11x0 (d20977 v h) b257 (neg2 b85) (neg2 b6) (neg2 b508) (neg2 b20) b21 b444 b2 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b102 : v 102 := u12x0 (d20980 v h) (neg2 b172) b257 b138 (neg2 b6) (neg2 b508) b10 b21 b444 b2 b60 (neg2 b18)
  have b27 : v 27 := u11x1 (d20979 v h) (neg2 b102) (neg2 b6) (neg2 b508) (neg2 b20) b10 b21 b444 b2 b60 (neg2 b18)
  have b17 : v 17 := u10x0 (d20981 v h) (neg2 b6) (neg2 b508) (neg2 b20) b10 b21 b444 b2 b60 (neg2 b18)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b323 : ¬ v 323 := u8x1 (d20976 v h) b33 (neg2 b102) b612 b34 (neg2 b58) b2 b60
  have b7 : v 7 := u7x1 (d20047 v h) b323 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b5 : v 5 := u8x3 (d15198 v h) b323 (neg2 b27) b9 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b3 : v 3 := u14x8 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b4 : ¬ v 4 := u8x0 (d20921 v h) (neg2 b3) (neg2 b6) (neg2 b63) b21 b444 (neg2 b58) (neg2 b18)
  have b95 : ¬ v 95 := u15x2 (d20166 v h) b34 (neg2 b102) (neg2 b137) (neg2 b172) b4 b19 (neg2 b17) b60 b548 b544 b612 b283 (neg2 b3) (neg2 b58)
  exact u8x8 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10

theorem d20983 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b20 : v 20 := u9x0 (d20973 v h) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b6 : ¬ v 6 := u10x0 (d20982 v h) (neg2 b508) (neg2 b20) (neg2 b29) b10 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b4 : v 4 := u9x0 (d20943 v h) (neg2 b85) b6 b544 b444 b543 b411 b443 b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b17 : v 17 := u12x0 (d20944 v h) (neg2 b4) b184 (neg2 b93) b182 b6 b576 (neg2 b68) b444 (neg2 b58) b443 (neg2 b18)
  have b323 : v 323 := u7x0 (d20975 v h) (neg2 b24) (neg2 b20) b59 (neg2 b58) b2 (neg2 b18)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  exact u8x8 (d20976 v h) b33 (neg2 b323) (neg2 b102) b612 b34 (neg2 b58) b2 b60

theorem d20984 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 30 ∨ ¬ v 86 ∨ v 193 ∨ v 252 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 79 ∨ v 508 ∨ v 34 ∨ ¬ v 20 ∨ ¬ v 29 ∨ v 10 ∨ v 21 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b95 : ¬ v 95 := u10x1 (d18747 v h) b304 b301 b349 b37 b21 b352 b508 (neg2 b86) b507
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  exact u9x9 (d19494 v h) (neg2 b8) b81 b253 b10 (neg2 b20) b21 b257 b258 b252

theorem d20985 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 4 ∨ ¬ v 548 ∨ ¬ v 86 ∨ v 252 ∨ ¬ v 102 ∨ v 508 ∨ v 34 ∨ v 10 ∨ v 21 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b95 : ¬ v 95 := u10x1 (d18747 v h) b304 b301 b349 b37 b21 b352 b508 (neg2 b86) b507
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b24 : v 24 := u3x2 h.g32.c2767 (neg2 b548) (neg2 b66)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : ¬ v 16 := u4x1 h.g2.c181 (neg2 b4) (neg2 b18) (neg2 b24)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d20986 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b20 : v 20 := u9x0 (d20973 v h) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b508 : ¬ v 508 := u9x0 (d20983 v h) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b19 : ¬ v 19 := u9x0 (d20119 v h) (neg2 b20) (neg2 b85) b60 b508 (neg2 b58) (neg2 b18) (neg2 b6) b10
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : v 548 := u10x1 (d19782 v h) b576 (neg2 b377) b19 b443 b444 b508 (neg2 b86) b21 b507
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b8 : ¬ v 8 := u16x0 (d20984 v h) (neg2 b30) (neg2 b86) b193 b252 (neg2 b102) (neg2 b6) b79 b508 b34 (neg2 b20) (neg2 b29) b10 b21 (neg2 b58) b60
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b4 : v 4 := u8x0 (d19760 v h) (neg2 b85) b508 b507 b60 (neg2 b379) b8 b10
  have b37 : v 37 := u13x0 (d20985 v h) (neg2 b4) (neg2 b548) (neg2 b86) b252 (neg2 b102) b508 b34 b10 b21 (neg2 b58) b60 (neg2 b18)
  have b38 : ¬ v 38 := u4x3 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b37)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b35 : v 35 := u5x1 (d18904 v h) b193 b194 b192 b79
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b22 : v 22 := u7x1 (d20149 v h) b544 b17 (neg2 b85) b3 (neg2 b58) b444
  exact u4x4 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d20987 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b20 : v 20 := u9x0 (d20973 v h) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b508 : ¬ v 508 := u9x0 (d20983 v h) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b85 : ¬ v 85 := u11x0 (d20986 v h) (neg2 b102) (neg2 b6) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u4x3 (d15548 v h) b2 b137 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b88 : ¬ v 88 := u10x8 (d19505 v h) b283 b331 b285 b286 b334 b34 b411 b333 b60
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b39 : ¬ v 39 := u3x0 (d18674 v h) (neg2 b23) (neg2 b20)
  have b81 : v 81 := u9x0 (d20958 v h) b253 b258 b257 b252 (neg2 b6) (neg2 b19) b10 b21
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  exact u5x5 (d18936 v h) b157 (neg2 b81) b159 b34 b158

theorem d20988 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 61 ∨ v 102 ∨ ¬ v 6 ∨ v 17 ∨ v 508 ∨ ¬ v 20 ∨ v 10 ∨ v 59 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b81 : v 81 := u8x0 (d18631 v h) (neg2 b8) b21 b102 b252 b257 (neg2 b20) b10
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b7 : ¬ v 7 := u3x0 (d18679 v h) (neg2 b13) (neg2 b39)
  have b586 : ¬ v 586 := u5x3 (d10838 v h) b61 b23 b21 (neg2 b81)
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b287 : ¬ v 287 := u6x1 (d10217 v h) b35 b586 (neg2 b95) b584 b583
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d20989 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 27 ∨ ¬ v 81 ∨ v 8 ∨ v 19 ∨ ¬ v 208 ∨ ¬ v 95 ∨ ¬ v 6 ∨ v 79 ∨ ¬ v 33 ∨ v 508 ∨ ¬ v 68 ∨ v 444 ∨ v 136 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b101 : ¬ v 101 := u9x3 (d18345 v h) (neg2 b94) b19 b27 b79 b289 b337 b443 b444
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  exact u6x6 (d17957 v h) b8 b136 b218 b219 (neg2 b208) (neg2 b68)

theorem d20990 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 4 ∨ v 544 ∨ ¬ v 85 ∨ v 17 ∨ v 444 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b22 : v 22 := u7x1 (d20149 v h) b544 b17 (neg2 b85) b3 (neg2 b58) b444
  exact u4x4 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d20991 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b20 : v 20 := u9x0 (d20973 v h) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b508 : ¬ v 508 := u9x0 (d20983 v h) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b102 : ¬ v 102 := u10x0 (d20987 v h) (neg2 b6) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b19 : ¬ v 19 := u9x0 (d20119 v h) (neg2 b20) (neg2 b85) b60 b508 (neg2 b58) (neg2 b18) (neg2 b6) b10
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b63 : ¬ v 63 := u9x4 (d20585 v h) b19 b17 (neg2 b18) b21 (neg2 b378) (neg2 b58) b373 b444
  have b61 : ¬ v 61 := u9x1 (d19926 v h) b17 b444 b373 b19 (neg2 b20) (neg2 b18) (neg2 b378) (neg2 b68)
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b8 : ¬ v 8 := u14x0 (d20988 v h) b61 b102 (neg2 b6) b17 b508 (neg2 b20) b10 b59 b21 b444 (neg2 b58) b2 (neg2 b18)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b4 : v 4 := u8x0 (d19760 v h) (neg2 b85) b508 b507 b60 (neg2 b379) b8 b10
  have b81 : v 81 := u11x0 (d18634 v h) b8 b63 b21 b102 b257 (neg2 b85) (neg2 b58) (neg2 b20) (neg2 b18) b10
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b3 : v 3 := u9x0 (d20990 v h) (neg2 b4) b544 (neg2 b85) b17 b444 (neg2 b58) b60 (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b27 : v 27 := u16x1 (d20989 v h) (neg2 b3) (neg2 b81) b8 b19 (neg2 b208) (neg2 b95) (neg2 b6) b79 (neg2 b33) b508 (neg2 b68) b444 b136 (neg2 b58) b443
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b101 : ¬ v 101 := u7x3 (d18425 v h) b1 b17 b25 (neg2 b86) (neg2 b94) (neg2 b58)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  exact u6x6 (d17957 v h) b8 b136 b218 b219 (neg2 b208) (neg2 b68)

theorem d20992 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b20 : v 20 := u9x0 (d20973 v h) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b508 : ¬ v 508 := u9x0 (d20983 v h) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b6 : ¬ v 6 := u9x0 (d20991 v h) (neg2 b29) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b37 : v 37 := u8x0 (d20969 v h) (neg2 b102) (neg2 b93) (neg2 b85) b508 b10 b21 (neg2 b58)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b544 : ¬ v 544 := u6x0 (d20971 v h) b34 (neg2 b37) b159 b158 (neg2 b29)
  have b4 : ¬ v 4 := u12x1 (d20944 v h) b17 b184 (neg2 b93) b182 b6 b576 (neg2 b68) b444 (neg2 b58) b443 (neg2 b18)
  exact u9x9 (d20943 v h) b4 (neg2 b85) b6 b544 b444 b543 b411 b443 b60

theorem d20993 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b29 : ¬ v 29 := u8x0 (d20992 v h) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b3 : ¬ v 3 := u10x2 (d18599 v h) b60 b4 (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b27 : v 27 := u14x3 (d20956 v h) b17 b138 b3 (neg2 b6) b508 b20 b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b81 : v 81 := u8x0 (d19632 v h) b88 b263 (neg2 b27) b10 b29 b253 (neg2 b6)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b39 : v 39 := u8x0 (d18483 v h) (neg2 b81) (neg2 b85) b580 b14 (neg2 b102) (neg2 b94) b579
  have b12 : ¬ v 12 := u3x0 (d18668 v h) (neg2 b8) (neg2 b38)
  have b34 : ¬ v 34 := u4x2 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b39)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  exact u5x5 (d9916 v h) b60 (neg2 b380) b12 b434 b433

theorem d20994 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b29 : ¬ v 29 := u8x0 (d20992 v h) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b3 : ¬ v 3 := u10x2 (d18599 v h) b60 b4 (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b17 : v 17 := u9x0 (d20993 v h) b20 b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b38 : ¬ v 38 := u3x2 (d18668 v h) (neg2 b12) (neg2 b8)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d20995 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 64 ∨ v 193 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 37 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 243 ∨ ¬ v 94 ∨ v 508 ∨ v 10 ∨ v 69 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b3 : ¬ v 3 := u10x2 (d18599 v h) b60 b4 (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b12 : ¬ v 12 := u3x0 (d18668 v h) (neg2 b8) (neg2 b38)
  have b25 : ¬ v 25 := u4x0 h.g5.c425 (neg2 b30) (neg2 b33) (neg2 b38)
  have b572 : ¬ v 572 := u3x0 h.g34.c3022 (neg2 b64) b12
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b1 : ¬ v 1 := u4x0 h.g1.c89 (neg2 b11) (neg2 b33) (neg2 b38)
  have b7 : ¬ v 7 := u3x0 (d18717 v h) (neg2 b11) (neg2 b38)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b328 : v 328 := u6x1 (d18790 v h) b325 b3 (neg2 b323) (neg2 b85) b327
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b53 : v 53 := u3x1 (d18811 v h) (neg2 b104) b243
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b52 : ¬ v 52 := u3x2 (d18672 v h) (neg2 b53) (neg2 b37)
  exact u2x2 h.g23.c2103 (neg2 b394) b52

theorem d20996 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b29 : ¬ v 29 := u8x0 (d20992 v h) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b20 : v 20 := u8x0 (d20994 v h) b576 b10 b21 b444 b2 b60 (neg2 b18)
  have b17 : ¬ v 17 := u7x3 (d19288 v h) b63 b21 (neg2 b376) (neg2 b18) b444 (neg2 b20)
  have b19 : ¬ v 19 := u9x0 (d20119 v h) (neg2 b20) (neg2 b85) b60 b508 (neg2 b58) (neg2 b18) (neg2 b6) b10
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b548 : v 548 := u10x1 (d19782 v h) b576 (neg2 b377) b19 b443 b444 b508 (neg2 b86) b21 b507
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b4 : v 4 := u17x0 (d20995 v h) (neg2 b64) b193 b17 (neg2 b20) (neg2 b37) (neg2 b6) (neg2 b85) b243 (neg2 b94) b508 b10 b69 b444 b2 b60 (neg2 b18)
  have b8 : ¬ v 8 := u4x1 h.g2.c177 (neg2 b4) (neg2 b18) (neg2 b20)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b3 : v 3 := u9x0 (d20990 v h) (neg2 b4) b544 (neg2 b85) b17 b444 (neg2 b58) b60 (neg2 b18)
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b25 : ¬ v 25 := u8x6 (d20864 v h) (neg2 b33) (neg2 b30) b193 b79 (neg2 b3) b194 (neg2 b6)
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b23 : ¬ v 23 := u4x3 h.g2.c180 (neg2 b4) (neg2 b14) (neg2 b18)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b65 : ¬ v 65 := u3x1 h.g32.c2766 (neg2 b548) b23
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b7 : ¬ v 7 := u3x0 (d18717 v h) (neg2 b11) (neg2 b38)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d20997 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 544 ∨ ¬ v 85 ∨ v 508 ∨ v 17 ∨ ¬ v 20 ∨ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b3 : ¬ v 3 := u10x2 (d18599 v h) b60 b4 (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b22 : v 22 := u7x1 (d20149 v h) b544 b17 (neg2 b85) b3 (neg2 b58) b444
  exact u4x4 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d20999 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 159 ∨ ¬ v 85 ∨ v 508 ∨ v 17 ∨ v 34 ∨ ¬ v 576 ∨ v 10 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b3 : ¬ v 3 := u10x2 (d18599 v h) b60 b4 (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b544 : v 544 := u11x1 (d20997 v h) b4 (neg2 b85) b508 b17 (neg2 b20) b10 b444 (neg2 b58) b2 b60
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  exact u5x5 (d18849 v h) b78 b157 b158 b34 b159

theorem d21000 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 35 ∨ ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 102 ∨ v 217 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 508 ∨ ¬ v 20 ∨ v 79 ∨ ¬ v 65 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c177 (neg2 b4) (neg2 b18) (neg2 b20)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b28 : ¬ v 28 := u3x0 (d18722 v h) (neg2 b37) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  have b86 : ¬ v 86 := u16x3 (d20193 v h) (neg2 b102) b35 (neg2 b33) (neg2 b4) b217 b8 b580 b612 (neg2 b20) b508 (neg2 b3) b21 (neg2 b58) b444 (neg2 b18)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  exact u2x2 h.g11.c965 (neg2 b192) b86

theorem d21001 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 85 ∨ ¬ v 29 ∨ ¬ v 6 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b576 : v 576 := u7x0 (d20996 v h) b10 b21 b444 b2 b60 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b17 : ¬ v 17 := u7x3 (d19288 v h) b63 b21 (neg2 b376) (neg2 b18) b444 (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b4 : v 4 := u13x0 (d20999 v h) b159 (neg2 b85) b508 b17 b34 (neg2 b576) b10 (neg2 b68) b444 (neg2 b58) b2 b60
  have b8 : ¬ v 8 := u4x1 h.g2.c177 (neg2 b4) (neg2 b18) (neg2 b20)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b3 : v 3 := u9x0 (d20990 v h) (neg2 b4) b544 (neg2 b85) b17 b444 (neg2 b58) b60 (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b37 : ¬ v 37 := u16x0 (d21000 v h) b35 (neg2 b3) (neg2 b4) (neg2 b102) b217 (neg2 b29) (neg2 b33) b508 (neg2 b20) b79 (neg2 b65) b21 b444 (neg2 b58) (neg2 b18)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b24 : v 24 := u3x2 h.g35.c3064 (neg2 b576) (neg2 b66)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b16 : ¬ v 16 := u4x1 h.g2.c181 (neg2 b4) (neg2 b18) (neg2 b24)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  exact u4x4 (d18863 v h) b218 b217 b8 b219

theorem d21002 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 29 ∨ ¬ v 6 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b576 : v 576 := u7x0 (d20996 v h) b10 b21 b444 b2 b60 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b17 : ¬ v 17 := u7x3 (d19288 v h) b63 b21 (neg2 b376) (neg2 b18) b444 (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b19 : ¬ v 19 := u9x0 (d20119 v h) (neg2 b20) (neg2 b85) b60 b508 (neg2 b58) (neg2 b18) (neg2 b6) b10
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b102 : ¬ v 102 := u10x0 (d21001 v h) (neg2 b85) (neg2 b29) (neg2 b6) b10 b21 b444 b2 b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b8 : ¬ v 8 := u14x0 (d20988 v h) b61 b102 (neg2 b6) b17 b508 (neg2 b20) b10 b59 b21 b444 (neg2 b58) b2 (neg2 b18)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b4 : v 4 := u8x0 (d19760 v h) (neg2 b85) b508 b507 b60 (neg2 b379) b8 b10
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b3 : v 3 := u9x0 (d20990 v h) (neg2 b4) b544 (neg2 b85) b17 b444 (neg2 b58) b60 (neg2 b18)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b81 : v 81 := u11x0 (d18634 v h) b8 b63 b21 b102 b257 (neg2 b85) (neg2 b58) (neg2 b20) (neg2 b18) b10
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b7 : ¬ v 7 := u3x0 (d18679 v h) (neg2 b13) (neg2 b39)
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  exact u8x8 (d18397 v h) b548 b7 (neg2 b86) b17 b19 (neg2 b58) (neg2 b378) b444

theorem d21003 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 6 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b576 : v 576 := u7x0 (d20996 v h) b10 b21 b444 b2 b60 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b85 : ¬ v 85 := u9x0 (d21002 v h) (neg2 b29) (neg2 b6) b10 b21 b444 b2 b60 (neg2 b18)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u4x3 (d15548 v h) b2 b137 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b88 : ¬ v 88 := u9x1 (d20088 v h) b34 b333 b285 b331 b283 (neg2 b102) b60 b411
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b143 : v 143 := u5x2 (d18214 v h) b2 b142 b144 b69
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b32 : ¬ v 32 := u4x3 h.g1.c84 (neg2 b13) (neg2 b15) (neg2 b31)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b39 : ¬ v 39 := u4x3 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b78 : v 78 := u5x0 (d18849 v h) b157 b158 b34 b159
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b254 : v 254 := u5x4 (d18947 v h) b252 (neg2 b78) b10 b253
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b40)

theorem d21004 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b576 : v 576 := u7x0 (d20996 v h) b10 b21 b444 b2 b60 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b17 : ¬ v 17 := u7x3 (d19288 v h) b63 b21 (neg2 b376) (neg2 b18) b444 (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b29 : ¬ v 29 := u8x0 (d21003 v h) (neg2 b6) b10 b21 b444 b2 b60 (neg2 b18)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : v 4 := u13x0 (d20999 v h) b159 (neg2 b85) b508 b17 b34 (neg2 b576) b10 (neg2 b68) b444 (neg2 b58) b2 b60
  have b19 : ¬ v 19 := u9x0 (d20119 v h) (neg2 b20) (neg2 b85) b60 b508 (neg2 b58) (neg2 b18) (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c177 (neg2 b4) (neg2 b18) (neg2 b20)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b3 : v 3 := u9x0 (d20990 v h) (neg2 b4) b544 (neg2 b85) b17 b444 (neg2 b58) b60 (neg2 b18)
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b23 : ¬ v 23 := u4x3 h.g2.c180 (neg2 b4) (neg2 b14) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b7 : v 7 := u8x1 (d18397 v h) b548 (neg2 b86) b17 b19 (neg2 b58) (neg2 b378) b444
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : ¬ v 38 := u3x2 (d18717 v h) (neg2 b7) (neg2 b11)
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d21005 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b576 : v 576 := u7x0 (d20996 v h) b10 b21 b444 b2 b60 (neg2 b18)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b17 : ¬ v 17 := u7x3 (d19288 v h) b63 b21 (neg2 b376) (neg2 b18) b444 (neg2 b20)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b6 : ¬ v 6 := u7x0 (d21004 v h) b10 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b37 : v 37 := u8x0 (d20969 v h) (neg2 b102) (neg2 b93) (neg2 b85) b508 b10 b21 (neg2 b58)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b4 : v 4 := u13x0 (d20999 v h) b159 (neg2 b85) b508 b17 b34 (neg2 b576) b10 (neg2 b68) b444 (neg2 b58) b2 b60
  have b28 : ¬ v 28 := u3x0 (d18722 v h) (neg2 b37) (neg2 b29)
  have b544 : ¬ v 544 := u6x0 (d20971 v h) b34 (neg2 b37) b159 b158 (neg2 b29)
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b3 : v 3 := u9x0 (d20990 v h) (neg2 b4) b544 (neg2 b85) b17 b444 (neg2 b58) b60 (neg2 b18)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b35 : v 35 := u16x1 (d21000 v h) (neg2 b37) (neg2 b3) (neg2 b4) (neg2 b102) b217 (neg2 b29) (neg2 b33) b508 (neg2 b20) b79 (neg2 b65) b21 b444 (neg2 b58) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b31)
  have b27 : ¬ v 27 := u4x0 h.g5.c435 (neg2 b29) (neg2 b35) (neg2 b37)
  exact u6x6 (d20635 v h) b26 b608 b27 (neg2 b101) b444 b6

theorem d21006 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 34 ∨ v 79 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b13 : v 13 := u8x0 (d18060 v h) b364 b316 b576 (neg2 b85) b14 (neg2 b93) (neg2 b58)
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b88 : ¬ v 88 := u2x1 h.g11.c966 (neg2 b192)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  exact u4x4 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23) (neg2 b24)

theorem d21007 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 94 ∨ v 25 ∨ v 4 ∨ v 17 ∨ ¬ v 85 ∨ v 20 ∨ v 576 ∨ v 608 ∨ v 444 ∨ v 331 ∨ v 283 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b31 : v 31 := u9x0 (d20438 v h) (neg2 b93) (neg2 b94) (neg2 b101) b608 b17 b25 (neg2 b58) b576
  exact u4x4 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26) (neg2 b31)

theorem d21008 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 34 ∨ v 25 ∨ ¬ v 3 ∨ v 17 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ v 59 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b173 : ¬ v 173 := u13x0 (d21006 v h) (neg2 b34) b79 b17 (neg2 b6) (neg2 b102) (neg2 b85) b20 b576 b444 (neg2 b58) b443 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b94 : v 94 := u6x2 (d20394 v h) b87 b8 (neg2 b19) b20 (neg2 b6)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b93 : ¬ v 93 := u15x0 (d21007 v h) (neg2 b94) b25 b4 b17 (neg2 b85) b20 b576 b608 b444 b331 b283 (neg2 b58) b443 (neg2 b18)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b30 : v 30 := u11x1 (d18136 v h) b22 b548 b580 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443
  have b5 : v 5 := u15x8 (d20444 v h) (neg2 b508) b22 b340 b339 (neg2 b172) b21 b17 b35 b59 (neg2 b3) (neg2 b58) b444 b443 (neg2 b6)
  have b26 : ¬ v 26 := u4x0 h.g5.c431 (neg2 b30) (neg2 b34) (neg2 b38)
  have b24 : ¬ v 24 := u15x0 (d20171 v h) (neg2 b102) (neg2 b19) (neg2 b86) b17 b59 (neg2 b85) b548 b612 b2 (neg2 b58) b444 (neg2 b5) (neg2 b18) (neg2 b6)
  have b101 : ¬ v 101 := u8x3 (d18108 v h) b26 b4 (neg2 b94) (neg2 b85) b331 b283 b411
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d21009 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 59 ∨ ¬ v 68 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b8 : v 8 := u18x0 (d21008 v h) (neg2 b34) b25 (neg2 b3) b17 b27 (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) b59 (neg2 b68) b21 b444 (neg2 b58) b2 (neg2 b18)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d21010 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 259 ∨ v 8 ∨ v 34 ∨ v 25 ∨ ¬ v 3 ∨ v 17 ∨ v 27 ∨ ¬ v 6 ∨ v 20 ∨ v 81 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b87 : v 87 := u6x0 (d20394 v h) b8 b94 (neg2 b19) b20 (neg2 b6)
  have b257 : v 257 := u5x0 (d18780 v h) b81 b21 b258 b259
  have b5 : ¬ v 5 := u11x0 (d20879 v h) b327 b279 b94 (neg2 b19) (neg2 b3) (neg2 b101) b25 (neg2 b6) b20 (neg2 b58)
  have b138 : ¬ v 138 := u9x0 (d18217 v h) (neg2 b87) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  exact u3x3 h.g8.c764 (neg2 b137) (neg2 b88) b34

theorem d21012 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 34 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b173 : ¬ v 173 := u16x0 (d21010 v h) b259 b8 b34 b25 (neg2 b3) b17 b27 (neg2 b6) b20 b81 b21 b444 (neg2 b58) b2 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : v 94 := u6x2 (d20394 v h) b87 b8 (neg2 b19) b20 (neg2 b6)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b15 : v 15 := u8x0 (d20873 v h) b369 b321 b24 (neg2 b102) (neg2 b86) b612 (neg2 b58)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b1 : ¬ v 1 := u4x0 h.g0.c7 (neg2 b15) (neg2 b3) (neg2 b16)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b101 : ¬ v 101 := u7x3 (d18425 v h) b1 b17 b25 (neg2 b86) (neg2 b94) (neg2 b58)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  exact u2x2 h.g12.c1081 (neg2 b219) b101

theorem d21013 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b34 : ¬ v 34 := u16x0 (d21009 v h) (neg2 b3) b17 (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) (neg2 b10) b59 (neg2 b68) b21 b444 (neg2 b58) b2 (neg2 b18)
  have b8 : v 8 := u15x0 (d21012 v h) b34 (neg2 b3) b17 (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) (neg2 b10) b21 b444 (neg2 b58) b2 (neg2 b18)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b323 : ¬ v 323 := u8x1 (d20976 v h) b33 (neg2 b102) b612 b34 (neg2 b58) b2 b60
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d21014 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 3 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 576 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  exact u11x11 (d20908 v h) b17 b3 (neg2 b6) b572 b544 b20 b576 b444 b2 b60 (neg2 b18)

end Cached8101.AsymSevenEight
